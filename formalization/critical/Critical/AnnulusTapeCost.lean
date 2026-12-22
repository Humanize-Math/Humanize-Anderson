import Critical.AnnulusTapeFactor
import Critical.AnnulusSource
import PAM4D.NoiseMollifierBounds
import PAM4D.NoisePhysicalScaling

/-! A scale-free factor for the mask variation after one insertion. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularCostFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def responseRate (_m : Method q.setup) :=
  8 + 2*q.setup.loss.K*(q.setup.M*jitterRate)

theorem responseRate_nn (m : Method q.setup) : 0 ≤ responseRate m := by
  have hh := jitter_nonneg
  have hm := q.setup.nonneg
  have hp := q.setup.loss.pos
  unfold responseRate
  positivity

theorem motion_rate (s : Gauge W φ m B A) (ha : 2 ≤ A) :
    (motionBudget s : ℝ) ≤ Real.exp (historyExponent m*A) * responseRate m := by
  rw [motionBudget_eq,responseRate]
  refine mul_le_mul_of_nonneg_left (add_le_add (le_refl _) ?_) (Real.exp_pos _).le
  have hf : 0 < (⌊A⌋₊:ℝ) := by linarith only [ha,Nat.lt_floor_add_one A]
  rw [← mul_assoc,← div_eq_mul_inv,div_le_iff₀ hf]
  have hk : (s.grid.k:ℝ) ≤ 2*q.setup.loss.K*(⌊A⌋₊:ℝ) := by
    refine s.grid.count.trans ?_
    rw [mul_assoc,mul_left_comm 2]
    exact mul_le_mul_of_nonneg_left (by linarith only [ha,Nat.lt_floor_add_one A]) q.setup.loss.pos.le
  exact (mul_le_mul_of_nonneg_right hk (mul_nonneg q.setup.nonneg jitter_nonneg)).trans_eq (by ring)

def sizeRate (φ : UnitTorusMollifier) := (2 * φ.radius)^2 * φ.bound

theorem sizeRate_nn (φ : UnitTorusMollifier) : 0 ≤ sizeRate φ :=
  mul_nonneg (sq_nonneg _) ((abs_nonneg _).trans (φ.bounded 0))

theorem test_bound (i : Cutoff) (hc : i.ε * φ.radius < 1 / 2) :
    ‖tests φ i.positive‖ ≤ sizeRate φ / i.ε^2 := by
  apply (ContinuousMap.norm_le _ (div_nonneg (sizeRate_nn _) (sq_nonneg _))).mpr
  intro y
  let hmeas := realMollifierDilation4_measurable i.ε φ.smooth.continuous.measurable
  let hsupp := realMollifierDilation4_support i.positive φ.support
  let hbnd := realMollifierDilation4_abs_bound i.positive φ.bounded
  have hr := mul_nonneg i.positive.le φ.radius_nonneg
  have hb : 0 ≤ φ.bound := (abs_nonneg _).trans (φ.bounded 0)
  have hp := i.positive
  refine (periodicMollifierNoiseTest_norm_eq le_rfl hr hmeas hsupp hbnd hc y).trans_le ?_
  refine (euclideanMollifierNoiseTest_norm_le hmeas hr
    (div_nonneg hb (pow_nonneg hp.le 4)) hsupp hbnd 0).trans_eq ?_
  unfold sizeRate
  field_simp
  ring

theorem injection_rate (j : ℕ) (hc : h.data.i.ε * φ.radius < 1 / 2) :
    ‖h.injection j‖ ≤ sizeRate φ * Real.exp (2*(A+2)) := by
  refine (h.injection_bound j).trans ((test_bound h.data.i hc).trans ?_)
  rw [div_eq_mul_inv,← one_div,Seed.inv_sq,data,record_length]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left h.hi (by norm_num))) (sizeRate_nn _)

theorem tapes_small (φ : UnitTorusMollifier) (m : Method q.setup) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input} (h : s.Room w),
      h.data.i.ε * φ.radius < 1 / 2 → ∀ j,
      (motionBudget s : ℝ) * ‖h.injection j‖ ≤ (β/2)^2 * Shot.speed m A := by
  have hb := sq_pos_of_pos (half_pos q.beta)
  filter_upwards [eventually_ge_atTop (2:ℝ),Real.tendsto_exp_atTop.eventually
    (eventually_ge_atTop (responseRate m * sizeRate φ / (β/2)^2))] with A ha he
  intro s w h hc j
  refine (mul_le_mul (motion_rate s ha) (h.injection_rate j hc) (norm_nonneg (h.injection j))
    (mul_nonneg (Real.exp_pos _).le (responseRate_nn m))).trans ?_
  calc
    _ = responseRate m * sizeRate φ * Real.exp (historyExponent m*A + 2*(A+2)) := by
      rw [Real.exp_add];ring
    _ ≤ Real.exp A * (β/2)^2 * Real.exp (historyExponent m*A + 2*(A+2)) :=
      mul_le_mul_of_nonneg_right ((div_le_iff₀ hb).mp he) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [mul_comm _ ((β/2)^2),mul_assoc,← Real.exp_add,Shot.speed]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith only [ha])) hb.le

end Room
end Gauge
end Critical.Shield.Method.Vary
