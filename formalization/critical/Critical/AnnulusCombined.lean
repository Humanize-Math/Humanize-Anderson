import Critical.AnnulusActual

/-! A scale-free factor for the mask variation after one insertion. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularWholeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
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
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical

namespace Room

variable (h : s.Room w)
local instance : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open scoped ScoreNoise
variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]

def combined (π : ℕ → H →L[ℝ] RealTorusL2) (j : ℕ) : H →L[ℝ] h.Tape j :=
  ContinuousLinearMap.pi fun i => (h.channels j i).lift.comp (π i)

theorem combined_bound (j : ℕ) (π : ℕ → H →L[ℝ] RealTorusL2) (hp : ∀ i, ‖π i‖ ≤ 1)
    {K : ℝ} (hk : 0 ≤ K) (hb : ∀ i, ‖(h.channels j i).lift‖ ≤ K) :
    ‖h.combined π j‖ ≤ K := by
  apply ContinuousLinearMap.opNorm_le_bound _ hk
  intro x
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  simp only [combined,ContinuousLinearMap.pi_apply,ContinuousLinearMap.comp_apply]
  exact ((h.channels j i).lift.le_opNorm _).trans
    (mul_le_mul (hb i) (((π i).le_opNorm x).trans
      (mul_le_of_le_one_left (norm_nonneg _) (hp i))) (norm_nonneg _) hk)

def jointInput (π : ℕ → H →L[ℝ] RealTorusL2) (hj : j ≤ s.grid.k) :
    Inputs ν₀ (h.tape j) (s.potentialAt j w) (h.combined π j)
      (h.potential_factor hj).choose (motionBudget s) where
  measured := h.measured_tape j
  lip := (h.potential_factor hj).choose_spec.1
  value := (h.potential_factor hj).choose_spec.2
  grad := (h.stripInput hj).grad

def jointRate (π : ℕ → H →L[ℝ] RealTorusL2) (j : ℕ) (z : ℕ → Ω) : H →L[ℝ] Operator :=
  if hj : j ≤ s.grid.k then (h.jointInput π hj).rate z else 0

theorem jointRate_bound (π : ℕ → H →L[ℝ] RealTorusL2) (hj : j ≤ s.grid.k) (z : ℕ → Ω) :
    ‖h.jointRate π j z‖ ≤ (motionBudget s:ℝ) * ‖h.combined π j‖ := by
  rw [jointRate,dif_pos hj]
  exact (h.jointInput π hj).rate_bound z

variable {Γ I : Type} [MeasurableSpace Γ] {ρ : Measure Γ} [IsFiniteMeasure ρ]
   (π : ℕ → H →L[ℝ] RealTorusL2)
   (b : Tangent.Motion (ℕ → Ω) Γ I H)
   [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
   [SecondCountableTopology (H →L[ℝ] ℝ)]

def jointResponse (ρ : Measure Γ) (j : ℕ) (z : ℕ → Ω) :=
  h.jointRate π j z (b.average ρ z)

structure Swirls (h : s.Room w) (π : ℕ → H →L[ℝ] RealTorusL2)
    (b : Tangent.Motion (ℕ → Ω) Γ I H) (ρ : Measure Γ) [IsFiniteMeasure ρ]
    (j : ℕ) where
  charts : b.Charts ν₀ ρ
  budget : ρ.real univ * (∫ x, ‖b.raw x.2 x.1‖^2 ∂(ν₀).prod ρ) ≤ Real.exp (52*A)
  turns : ∀ᵐ t ∂ρ, ∀ i, ∀ hi : i ∈ b.active t,
    Nonempty (Spin (charts.cell t i hi) (h.tape j) (h.combined π j) (b.h t i.2))

variable {b} {h} {π}

def Swirls.actual (r : h.Swirls π b ρ j) (hj : j ≤ s.grid.k)
    (hu : (motionBudget s:ℝ)*‖h.combined π j‖ ≤ (β/2)^2 * Shot.speed m A) :
    Shot.Source s (s.potentialAt j w) where
  E := h.Tape j
  H := H
  Γ := Γ
  I := I
  ρ := ρ
  b := b
  charts := r.charts
  budget := r.budget
  X := h.tape j
  field := (h.potential_factor hj).choose
  inject := h.combined π j
  measured := h.measured_tape j
  shifts := h.shifts_tape j
  C := motionBudget s
  lip := (h.potential_factor hj).choose_spec.1
  value := (h.potential_factor hj).choose_spec.2
  size := hu
  rotations := r.turns

theorem Swirls.response (r : h.Swirls π b ρ j) (hj : j ≤ s.grid.k)
    (hu : (motionBudget s:ℝ)*‖h.combined π j‖ ≤ (β/2)^2 * Shot.speed m A) :
    (r.actual hj hu).response = h.jointResponse π b ρ j := by
  funext z
  rw [jointResponse,jointRate,dif_pos hj]
  rfl

theorem Swirls.transports (p : s.Shot y) (r : h.Swirls π b ρ (s.grid.firstFace y))
    (hu : ∀ l ≤ s.grid.k, (motionBudget s:ℝ)*‖h.combined π l‖ ≤ (β/2)^2 * Shot.speed m A) :
    p.Transport h (h.jointResponse π b ρ (s.grid.firstFace y)) ∧
    p.FixedTransport h (h.jointResponse π b ρ (s.grid.firstFace y)) := by
  rw [← r.response p.bound (hu _ p.bound)]
  exact p.from_source h (r.actual p.bound (hu _ p.bound))

end Room
end Gauge
end Critical.Shield.Method.Vary
