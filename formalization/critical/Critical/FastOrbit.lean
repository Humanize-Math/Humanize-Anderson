import Critical.FastRows
import Critical.FastEnvelope
import Critical.FastSection

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance fastrowsFastEnvelopeSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local notation "I" => Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M : ℝ}

open scoped NNReal
open Coordinates
set_option maxHeartbeats 630000

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {L : ℝ≥0}
  {b : ℝ → Modes.Sample Ω} {r N W K δ D ξ : ℝ} {w : Fast} {P : Ω → Op}

def measuredShift (μ : Measure Ω) (N t : ℝ) (a : Kinetic) (d : Modes.Sample Ω)
    (P : Ω → Op) (x : Kinetic) : Fast :=
  shift μ N (ordinary d t x) (tangentEntry d t a P x)

def Cumulants (μ : Measure Ω) (D N W ξ t : ℝ) (a : Kinetic) (d : Modes.Sample Ω)
    (P : Ω → Op) : Prop :=
  Connected μ D N W ξ a (free t a) (fun s => ordinary d t (line a s))
    (fun s => tangentEntry d t a P (line a s)) (energy d t a) (markedEnergy d t a P)

theorem Cumulants.change (h : Cumulants μ D N W ξ t a d P)
    (hs : Safe d t a M) (hp : Mark P) (hn : 0 < N) :
    Change D N W ξ a (reading μ N t d 0) (reading μ N t d a)
      (measuredShift μ N t a d P 0) (measuredShift μ N t a d P a) := by
  let g := hs.measurements hp
  have he := (Connected.charges h g).change hn g
  simp only [line,sub_self,zero_smul,sub_zero,one_smul] at he
  exact he

theorem Track.differentiate (h : Track b t a M L) (hp : Mark P) (hr : r ∈ Ioo (0:ℝ) 1)
    (hd : ∀ᵐ z ∂μ, HasDerivAt (fun u => reaction (b u) t a z) (P z) r)
    (hs : s ∈ Icc (0:ℝ) 1) :
    HasDerivAt (fun u => reading μ N t (b u) (line a s))
      (measuredShift μ N t a (b r) P (line a s)) r := by
  have hg := h.safe r (Ioo_subset_Icc_self hr)
  refine raw_derivative (V := fun u => ordinary (b u) t (line a s)) N (line a s) hr
    (h.rows hs) (fun k => (hg.tangentMom hp k).meas s hs) ?_
  intro k
  filter_upwards [hd] with z hz
  have he := restart_tangent (A := fun u => (b u).A z)
    (S := fun u => reaction (b u) t (line a s) z)
    (U := screen t a) (V := screen t (line a s))
    (by filter_upwards [Icc_mem_nhds hr.1 hr.2] with u hu; exact ((h.safe u hu).origin.solve z).1)
    (by filter_upwards [Icc_mem_nhds hr.1 hr.2] with u hu; exact ((h.safe u hu s hs).solve z).1) hz
  exact physical_deriv (torusOperatorMode 1 k) (refSum t (line a s) k) he

structure Orbit (μ : Measure Ω) (b : ℝ → Modes.Sample Ω) (t : ℝ) (a : Kinetic) (w : Fast)
    (W K N δ D ξ : ℝ) : Prop where
  regular : ∃ M L, Track b t a M L
  fixed : ∀ u ∈ Icc (0:ℝ) 1, reading μ N t (b u) 0 ∈ box D
  arc : ∀ᵐ r : ℝ, r ∈ Ioo (0:ℝ) 1 → ∃ P : Ω → Op,
    Mark P ∧ (∀ᵐ z ∂μ, HasDerivAt (fun u => reaction (b u) t a z) (P z) r) ∧
    Cumulants μ D N W ξ t a (b r) P ∧
    AtAnchor (N • tangent (reading μ N t (b r) a) (measuredShift μ N t a (b r) P a))
      w W (K/2) N (N^(-δ))

theorem Orbit.actual (h : Orbit μ b t a w W K N δ D ξ) (hn : 0 < N) :
    Actual (fun u x => reading μ N t (b u) x) a w W K N δ D ξ := by
  obtain ⟨M,L,g⟩ := h.regular
  refine ⟨?_,h.fixed,?_⟩
  · have hs := raw_lip (V := fun u => ordinary (b u) t (line a 1)) μ N 0
      (g.rows (right_mem_Icc.mpr zero_le_one))
    simp only [line,sub_self,zero_smul] at hs
    exact hs
  filter_upwards [h.arc] with r hr h₀
  obtain ⟨P,hp,hd,hc,ha⟩ := hr h₀
  have h₁ := g.differentiate (N := N) hp h₀ hd (right_mem_Icc.mpr zero_le_one)
  have h₂ := g.differentiate (N := N) hp h₀ hd (left_mem_Icc.mpr zero_le_one)
  simp only [line,sub_zero,one_smul,sub_self,zero_smul] at h₁ h₂
  exact ⟨_,_,h₁,h₂,hc.change (g.safe _ (Ioo_subset_Icc_self h₀)) hp hn,ha⟩

end Critical.LinearFlow.Meter

