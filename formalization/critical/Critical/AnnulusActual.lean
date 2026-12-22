import Critical.AnnulusTapeCost

/-! A scale-free factor for the mask variation after one insertion. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularFlowFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
open scoped ScoreNoise

namespace Room

variable (h : s.Room w)
local instance : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

variable {Γ I : Type} [MeasurableSpace Γ] {ρ : Measure Γ} [IsFiniteMeasure ρ]
   (b : Tangent.Motion (ℕ → Ω) Γ I RealTorusL2)

def stripInput (hj : j ≤ s.grid.k) :
    Inputs ν₀ (h.tape j) (s.potentialAt j w) (h.injection j)
      (h.potential_factor hj).choose (motionBudget s) where
  measured := h.measured_tape j
  lip := (h.potential_factor hj).choose_spec.1
  value := (h.potential_factor hj).choose_spec.2
  grad := ((h.shifts_tape j).variation (h.potential_factor hj).choose_spec.1).some

def stripRate (j : ℕ) (z : ℕ → Ω) : RealTorusL2 →L[ℝ] Operator :=
  if hj : j ≤ s.grid.k then (h.stripInput hj).rate z else 0

def stripResponse (ρ : Measure Γ) (j : ℕ) (z : ℕ → Ω) :=
  h.stripRate j z (b.average ρ z)

theorem stripRate_bound (hj : j ≤ s.grid.k) (z : ℕ → Ω) :
    ‖h.stripRate j z‖ ≤ (motionBudget s:ℝ) * ‖h.injection j‖ := by
  rw [stripRate,dif_pos hj]
  exact (h.stripInput hj).rate_bound z

structure Rotations (h : s.Room w) (b : Tangent.Motion (ℕ → Ω) Γ I RealTorusL2)
    (ρ : Measure Γ) [IsFiniteMeasure ρ] (j : ℕ) where
  charts : b.Charts ν₀ ρ
  budget : ρ.real univ * (∫ x, ‖b.raw x.2 x.1‖^2 ∂(ν₀).prod ρ) ≤ Real.exp (52*A)
  turns : ∀ᵐ t ∂ρ, ∀ i, ∀ hi : i ∈ b.active t,
    Nonempty (Spin (charts.cell t i hi) (h.tape j) (h.injection j) (b.h t i.2))

private theorem dual_space :
    SecondCountableTopology (RealTorusL2 →L[ℝ] ℝ) :=
  (InnerProductSpace.toDual ℝ RealTorusL2).symm.isometry.isEmbedding.secondCountableTopology

variable {b} {h}

def Rotations.actual (r : h.Rotations b ρ j) (hj : j ≤ s.grid.k)
    (hu : (motionBudget s:ℝ)*‖h.injection j‖ ≤ (β/2)^2 * Shot.speed m A) :
    Shot.Source s (s.potentialAt j w) where
  E := h.Tape j
  H := RealTorusL2
  dual := dual_space
  Γ := Γ
  I := I
  ρ := ρ
  b := b
  charts := r.charts
  budget := r.budget
  X := h.tape j
  field := (h.potential_factor hj).choose
  inject := h.injection j
  measured := h.measured_tape j
  shifts := h.shifts_tape j
  C := motionBudget s
  lip := (h.potential_factor hj).choose_spec.1
  value := (h.potential_factor hj).choose_spec.2
  size := hu
  rotations := r.turns

theorem Rotations.response (r : h.Rotations b ρ j) (hj : j ≤ s.grid.k)
    (hu : (motionBudget s:ℝ)*‖h.injection j‖ ≤ (β/2)^2 * Shot.speed m A) :
    (r.actual hj hu).response = h.stripResponse b ρ j := by
  funext z
  rw [stripResponse,stripRate,dif_pos hj]
  rfl

theorem Rotations.transports (p : s.Shot y) (r : h.Rotations b ρ (s.grid.firstFace y))
    (hu : ∀ l, (motionBudget s:ℝ)*‖h.injection l‖ ≤ (β/2)^2 * Shot.speed m A) :
    p.Transport h (h.stripResponse b ρ (s.grid.firstFace y)) ∧
    p.FixedTransport h (h.stripResponse b ρ (s.grid.firstFace y)) := by
  rw [← r.response p.bound (hu _)]
  exact p.from_source h (r.actual p.bound (hu _))

end Room
end Gauge
end Critical.Shield.Method.Vary
