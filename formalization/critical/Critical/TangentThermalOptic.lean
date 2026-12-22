import Critical.TangentThermalHalf

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ovThermalOpticInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance ovThermalOpticTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Tangent.Origin TwoLoop.Physical

namespace Gauge



local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {v : Input} {σ ρ κ τ : ℝ}




open Outer.Residual
variable {E : Set (ℕ → Ω)} {x x' : UnitTorus} {f : H}



open scoped ComplexConjugate
open Room

/-- A face of the short mesh. At a shared endpoint either choice is allowed. -/
structure Optic (s : Gauge W φ m B A) (y : ℝ) (j : ℕ) : Prop where
  bound : j ≤ s.grid.k
  arc : y ∈ s.grid.arc j

open Shot Outer
namespace Optic
variable (p : s.Optic y j) (h : s.Room w)

def contact := Aperture.half (h.contact p.bound p.arc)

local notation "c₀" => p.contact h
local notation "k₀" => j



def tangentMap (z : ℕ → Ω) : Input →ₗ[ℝ] UnitTorusOperator where
  toFun v := sandwich (c₀) z v.2.1 (h.tangentJet (k₀) z v)
  map_add' u v := by
    have hh := sandwich_shift (c₀) z u.2.1 v.2.1 1
      (h.tangentJet (k₀) z u) (h.tangentJet (k₀) z v)
    simp only [one_smul] at hh
    rw [map_add]
    exact hh
  map_smul' t v := by
    let D := h.tangentJet (k₀) z v
    have hh := sandwich_shift (c₀) z (0:State) v.2.1 t 0 D
    have hz := sandwich_shift (c₀) z (0:State) 0 1 0 0
    simp only [one_smul,add_zero] at hz
    have h₀ := add_left_cancel ((add_zero (sandwich (c₀) z 0 0)).trans hz)
    rw [zero_add,zero_add,← h₀,zero_add] at hh
    rw [map_smul]
    exact hh

def forwardMap (a : ℝ) (z : ℕ → Ω) : Tangent.Match.Velocity MatrixData →ₗ[ℝ] UnitTorusOperator :=
  (p.tangentMap h z).comp (forward a w.2.1.2.1)


theorem tangentMap_eq (hw : ∀ᶠ u in 𝓝 w, s.Room u) (v : Input) :
    ∀ᵐ z ∂(ν₀).restrict (h.safe j), p.tangentMap h z v =
      sandwich (c₀) z v.2.1 (h.jet v s.surface j z) := by
  filter_upwards [h.tangentJet_eq hw p.bound v] with z hz
  exact congrArg (sandwich (c₀) z v.2.1) hz

open RollingNoise.Six Outer.Residual.Touch

open Outer.Start Outer.Modulation
local notation "ν₁" => Seed.product P
local notation "E₀" => h.safe (k₀)
local notation "X₀" => allowance β A
local notation "D₀" => (q.setup.potential+1)*startFactor B
variable {Y : ℝ} {d₀ : JetSplit φ}

structure Zones (p : s.Optic y j) (h : s.Room w) (C σ : ℝ) : Prop where
  regular : Regular (p.contact h) C
  positive : 0 < A
  big : 1 ≤ X₀
  cost : 0 ≤ D₀
  reserve : (p.contact h).S*s.reserve ≤ D₀*A
  budget : D₀*A ≤ X₀
  fee : D₀*A*((C+1)*X₀⁻¹) ≤ 1/A
  derivative : C*(4*X₀^2*((C+1)*(X₀⁻¹)^3)) ≤ 1/A
  speed : (1+amplification m)^(j) ≤ X₀
  distant : Remote (ν₁) (h.earlier (j)) 512 (X₀⁻¹) (A^2*σ)
  dynamic : ∀ v, Remote (ν₁) (h.earlierJet (j) v) 256 ((X₀⁻¹)^3) (A^2*σ)
  free : ∀ x, Patch (fun _ : ℕ → Ω => Start.free (p.contact h) x)
    C (A^2*σ) (X₀⁻¹) x
  actual : ∀ x, Patch (resolved (p.contact h) x) C (A^2*σ) ((X₀⁻¹)^3) x

theorem Zones.prior {p : s.Optic y j} {h : s.Room w} (r : p.Zones h C σ) :
    ∀ z, (p.contact h).S*‖h.earlier (j) z‖ ≤ D₀*A := by
  intro z
  exact (mul_le_mul_of_nonneg_left (h.prior_size p.bound p.arc z)
    (p.contact h).positive.le).trans r.reserve

theorem Zones.before {p : s.Optic y j} {h : s.Room w} (r : p.Zones h C σ) (x : UnitTorus) :
    let a := p.contact h
    Major (ν₁) (h.safe j) 512 (fun z => a.S*‖h.earlier j z (Start.free a x)‖) (1/A) ∧
      Major (ν₁) (h.safe j) 512 (fun z => a.S*‖h.earlier j z (resolved a x z)‖) (1/A) := by
  intro a
  have hc := zero_le_one.trans r.regular.big
  have hd := mul_nonneg r.cost r.positive.le
  have hp := inv_nonneg.mpr (zero_le_one.trans r.big)
  have he : D₀*A*(C*X₀⁻¹+X₀⁻¹) ≤ 1/A := le_trans (le_of_eq (by ring)) r.fee
  refine ⟨(r.distant.fixed hp hc hp hd r.prior (r.free x)).less he,?_⟩
  have hh : Patch (resolved a x) C (A^2*σ) (X₀⁻¹) x := by
    intro z
    have hu := (r.actual x) z
    exact ⟨hu.1,hu.2.trans (pow_le_of_le_one hp (inv_le_one_of_one_le₀ r.big) (by decide))⟩
  exact (r.distant.fixed hp hc hp hd r.prior hh).less he
variable {p h}

theorem Zones.dynamic_weight (hw : ∀ᶠ u in 𝓝 w, s.Room u) (r : p.Zones h C σ)
    (hy : 0 ≤ Y) (hv : ‖v.2.1.2.2‖ ≤ Y)
    (hk : Major (ν₁) (E₀) 256 (fun z => (c₀).S*‖h.initialJet v s.surface z‖) (X₀*Y)) :
    Major (ν₁) (E₀) 256 (fun z => (c₀).S*‖h.earlierJet (k₀) v z‖) (4*X₀^2*Y) := by
  have hx := zero_le_one.trans r.big
  have hs := (c₀).positive
  have hk' : Major (ν₁) (E₀) 256 (fun z => (c₀).S*h.weightAt v z) (X₀*Y+X₀*Y) := by
    refine ((Major.fixed (by decide : 0 < 256) (mul_nonneg hx hy)).add hk).mono le_rfl
      (.of_forall fun z => ?_)
    rw [weightAt,mul_max_of_nonneg _ _ hs.le]
    refine max_le ?_ (le_add_of_nonneg_left (mul_nonneg hx hy))
    rw [mul_left_comm,mul_comm ‖_‖]
    exact (mul_le_mul (r.reserve.trans r.budget) hv (norm_nonneg _) hx).trans
      (le_add_of_nonneg_right (by positivity))
  refine (hk'.scale (by positivity : 0 ≤ 2*X₀)).mono (le_of_eq (by ring)) ?_
  filter_upwards [ae_restrict_of_ae (h.speed_bound hw v p.bound),
    ae_restrict_mem (h.safe_meas p.bound)] with z hz he
  refine (mul_le_mul_of_nonneg_left (hz (h.safe_good he)) hs.le).trans ?_
  have hd : 0 ≤ h.weightAt v z := (norm_nonneg _).trans (le_max_right _ _)
  rw [mul_left_comm (c₀).S]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left r.speed (by norm_num))
    (mul_nonneg hs.le hd)

theorem Zones.dynamic_test (hw : ∀ᶠ u in 𝓝 w, s.Room u) (r : p.Zones h C σ)
    (hy : 0 ≤ Y) (hv : ‖v.2.1.2.2‖ ≤ Y)
    (hk : Major (ν₁) (E₀) 256 (fun z => (c₀).S*‖h.initialJet v s.surface z‖) (X₀*Y)) :
    Start.Test (ν₁) (E₀) (c₀) (h.earlierJet (k₀) v) (1/A*Y) := by
  have hc := zero_le_one.trans r.regular.big
  have hx := zero_le_one.trans r.big
  have hu := pow_nonneg (inv_nonneg.mpr hx) 3
  intro x x'
  refine ((r.dynamic v).paid hu hc hu (r.dynamic_weight hw hy hv hk) r.actual
    r.regular x x').less ?_
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right r.derivative hy)
end Optic
end Gauge
end Critical.Shield.Method.Vary

