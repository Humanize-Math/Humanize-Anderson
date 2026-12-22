import Critical.AnnulusBallSensor

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusBallDriftInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 390000
set_option synthInstance.maxHeartbeats 96000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


open Shot Alarm.OffBall
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

namespace Room
open Tangent Even
variable (h : s.Room w) {l : ℕ}

theorem touch_drift {γ : ℝ} (he : h.Activation j (Real.exp (-γ*A)))
    (hl : l < j) (hj : j ≤ s.grid.k) (y : UnitTorus) {X : ℝ} (hx : 0 ≤ X) :
    Bound ν₀ 128 ((h.touch l y).indicator (fun _ => X)) (7^4*(Real.exp (-(γ/128)*A)*X)) := by
  refine h.touch_sum l (by decide) (hl.trans_le hj) y measurable_const (by positivity) ?_
  intro i
  have hh : (ν₀).real (h.alarmCell l i) ≤ Real.exp (-γ*A) := by
    rw [alarmCell,m.readMask_real]
    exact he l hl i
  apply Bound.indicator _ (h.occupied_meas l i)
  apply Bound.of_moment (by decide) (by positivity) aestronglyMeasurable_const (integrable_const _)
  rw [setIntegral_const,smul_eq_mul,Real.norm_of_nonneg hx,mul_pow,← Real.exp_nat_mul]
  push_cast
  rw [show 128*(-(γ/128)*A) = -γ*A by ring]
  exact mul_le_mul_of_nonneg_right hh (pow_nonneg hx _)

theorem drift_payment {γ : ℝ} (hg : 0 < γ) (p : ℕ) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      {j l : ℕ}, h.Activation j (Real.exp (-γ*A)) → l < j → j ≤ s.grid.k →
      ∀ (y : UnitTorus) {X : ℝ}, 0 ≤ X →
      Bound ν₀ 128 ((h.touch l y).indicator (fun _ => A^p*X)) (Real.exp (-(γ/256)*A)*X) := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑p) (γ/256) (by positivity : 0 < γ/256))
  filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1 / 7^4))] with A ha
  intro s w h j l he hl hj y X hx
  have hA := s.pos
  refine (h.touch_drift he hl hj y (mul_nonneg (pow_nonneg hA.le p) hx)).mono ?_
  rw [show -(γ/128)*A = -(γ/256)*A+ -(γ/256)*A by ring,Real.exp_add]
  have hp : A^p*Real.exp (-(γ/256)*A) ≤ 1 / 7^4 := by simpa only [Real.rpow_natCast] using ha.le
  refine le_trans (b:=(7^4*(A^p*Real.exp (-(γ/256)*A)))*(Real.exp (-(γ/256)*A)*X))
    (le_of_eq (by ring)) (mul_le_of_le_one_left (by positivity) ?_)
  linarith only [hp]

end Room

end Gauge
end Critical.Shield.Method.Vary

