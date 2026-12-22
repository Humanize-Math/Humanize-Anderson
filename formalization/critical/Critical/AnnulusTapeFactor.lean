import Critical.AnnulusTape

/-! A scale-free factor for the mask variation after one insertion. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularParamFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def motionBudget (s : Gauge W φ m B A) : ℝ≥0 := Real.toNNReal <|
  Real.exp (historyExponent m*A) *
    (8 + (s.grid.k:ℝ)*(q.setup.M*jitterRate*(⌊A⌋₊:ℝ)⁻¹))

theorem motionBudget_eq (s : Gauge W φ m B A) :
    (motionBudget s : ℝ) = Real.exp (historyExponent m*A) *
      (8 + (s.grid.k:ℝ)*(q.setup.M*jitterRate*(⌊A⌋₊:ℝ)⁻¹)) := by
  have hh := jitter_nonneg
  have hm := q.setup.nonneg
  exact Real.coe_toNNReal _ (by positivity)

variable {z z' : ℕ → Ω}
local notation "Δ" => dist (h.tape j z) (h.tape j z')

theorem potential_pair (hj : j ≤ s.grid.k) (hz : h.Accurate j z) (hz' : h.Accurate j z') :
    dist (s.potentialAt j w z) (s.potentialAt j w z') ≤ motionBudget s * Δ := by
  have hu : ‖coupling h.data.i.strength h.data.i.ε‖ ≤ 8 := by
    change ‖h.data.g‖ ≤ 8
    rw [Real.norm_of_nonneg ((div_nonneg Real.pi_pos.le (Real.sqrt_nonneg _)).trans h.coupling_min)]
    exact h.coupling_max
  have hi := (h.tape_initial hz hz').trans (mul_le_mul_of_nonneg_right hu dist_nonneg)
  rw [dist_eq_norm,motionBudget_eq,mul_assoc]
  refine (tape_exp h z z' hj (by positivity) hi (h.tape_aux hz hz')).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  rw [add_mul]
  have hh := jitter_nonneg
  have hm := q.setup.nonneg
  refine add_le_add (le_refl _) ?_
  simp only [mul_assoc]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) (by positivity)

theorem potential_factor (hj : j ≤ s.grid.k) :
    ∃ V : h.Tape j → Operator, LipschitzWith (motionBudget s) V ∧
      ∀ᵐ z ∂ν₀, V (h.tape j z) = s.potentialAt j w z := by
  exact (h.shifts_tape j).factor (S:={z | h.Accurate j z}) (h.measured_tape j)
    (h.accurate j) (fun _ hz _ hz' => h.potential_pair hj hz hz')

end Room
end Gauge
end Critical.Shield.Method.Vary
