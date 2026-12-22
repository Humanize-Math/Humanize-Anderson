import Critical.FastScreenLine
import Critical.FastTransport
import Critical.FastEntryDeriv
import Critical.TensorSolve
import Critical.ReadoutLine

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

attribute [local instance] Critical.fourier_separable
local notation "I" => Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M : ℝ}

def reaction (d : Modes.Sample Ω) (t : ℝ) (x : Coordinates.Kinetic) (z : Ω) : Op :=
  resolved (addBounded (d.A z) (screen t x))

structure Secure (d : Modes.Sample Ω) (t : ℝ) (x : Coordinates.Kinetic) (M : ℝ) : Prop where
  positive : 0 < t
  small : ‖x‖ ≤ 1/8
  amount : 0 < M
  gap : ∀ z (u : UnitTorusDomain), ‖(u:E₀)‖^2 ≤
    M*(⟪addBounded (d.A z) (screen t x) u,(u:E₀)⟫_ℂ).re

namespace Secure
variable (h : Secure d t x M)
include h

theorem solve (z : Ω) :
    IsDomainInverse (addBounded (d.A z) (screen t x)) (reaction d t x z) ∧
      ‖reaction d t x z‖ ≤ M := by
  obtain ⟨R,hr,hb⟩ := d.solve z (screen t x) h.amount (h.gap z)
  have he : ∃ T, IsDomainInverse (addBounded (d.A z) (screen t x)) T := ⟨R,hr⟩
  rw [reaction,resolved,dif_pos he,he.choose_spec.unique hr]
  exact ⟨hr,hb⟩

theorem measurable : Measurable (reaction d t x) :=
  d.inverse_measurable (screen t x) fun z => (h.solve z).1

theorem symmetric (z : Ω) : Symmetric (reaction d t x z) := by
  let L := screen t x
  let A := addBounded (d.A z) L
  let R := reaction d t x z
  have hs : IsDomainInverse A R := (h.solve z).1
  let f (u : E₀) : UnitTorusDomain := ⟨R u,hs.inDomain u⟩
  have hh (u v : UnitTorusDomain) : ⟪A u,(v:E₀)⟫_ℂ = ⟪(u:E₀),A v⟫_ℂ := by
    change ⟪d.A z u + screen t x (u:E₀),(v:E₀)⟫_ℂ =
      ⟪(u:E₀),d.A z v + screen t x (v:E₀)⟫_ℂ
    rw [inner_add_left,inner_add_right,d.symmetric,screen_symmetric h.positive h.small]
  intro u v
  have he := hh (f u) (f v)
  rw [show A (f u) = u from hs.apply_inverse _,show A (f v) = v from hs.apply_inverse _] at he
  exact he.symm

theorem compact (z : Ω) : IsCompactOperator (reaction d t x z) := by
  let R := reaction d t x z
  have hs := (h.solve z).1
  have he : R = d.ref.G * (1-(d.V z + screen t x)*R) := by
    ext u : 1
    let f : UnitTorusDomain := ⟨R u,hs.inDomain u⟩
    have hh : d.A z f + screen t x (R u) = u := hs.apply_inverse u
    rw [d.apply,add_assoc] at hh
    change R u = d.ref.G (u-(d.V z (R u) + screen t x (R u)))
    rw [← eq_sub_of_add_eq hh]
    exact (d.ref.inv.inverse_apply f).symm
  change IsCompactOperator R
  rw [he]
  exact d.ref.compact.comp_clm _

end Secure

def Safe (d : Modes.Sample Ω) (t : ℝ) (a : Coordinates.Kinetic) (M : ℝ) : Prop :=
  ∀ s ∈ Icc (0:ℝ) 1, Secure d t (line a s) M

theorem Safe.origin (h : Safe d t a M) : Secure d t a M := by
  simpa only [line,sub_zero,one_smul] using h 0 (left_mem_Icc.mpr zero_le_one)

theorem Safe.endPoint (h : Safe d t a M) : Secure d t 0 M := by
  simpa only [line,sub_self,zero_smul] using h 1 (right_mem_Icc.mpr zero_le_one)

theorem Safe.along (h : Safe d t a M) (z : Ω) (hs : s ∈ Ioo (0:ℝ) 1) :
    ∀ᶠ u in 𝓝 s, IsDomainInverse (addBounded (d.A z) (screen t (line a u)))
      (reaction d t (line a u) z) :=
  (show ∀ᶠ u in 𝓝 s, u ∈ Icc (0:ℝ) 1 from Icc_mem_nhds hs.1 hs.2).mono
    fun u hu => ((h u hu).solve z).1

end Critical.LinearFlow.Meter

