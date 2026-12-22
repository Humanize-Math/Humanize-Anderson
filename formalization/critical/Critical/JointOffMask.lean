import Critical.JointOffPaths
import Critical.AlarmProjectionShift

/-! Removing a small neighbourhood in the rescaled window. The
discarded test has small L² norm, uniformly in the center of the ball. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method
open scoped FixedMass Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 440000

def cutoff (u : ℝ) (y : UnitTorus) : C(UnitTorus,ℝ) :=
  ⟨fun x => min 1 (max 0 (dist x y/u - 3)),by fun_prop⟩

theorem cutoff_range (u : ℝ) (x y : UnitTorus) :
    0 ≤ cutoff u y x ∧ cutoff u y x ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

theorem cutoff_zero {u : ℝ} (hu : 0 < u) {x y : UnitTorus} (h : dist x y ≤ 3*u) :
    cutoff u y x = 0 := by
  have he := sub_nonpos.mpr ((div_le_iff₀ hu).mpr h)
  exact (congrArg (min (1:ℝ)) (max_eq_left he)).trans (min_eq_right zero_le_one)

theorem cutoff_one {u : ℝ} (hu : 0 < u) {x y : UnitTorus} (h : 4*u ≤ dist x y) :
    cutoff u y x = 1 :=
  min_eq_left (le_max_of_le_right (by linarith only [(le_div_iff₀ hu).mpr h]))

def energy (f : C(UnitTorus,ℝ)) := ‖ContinuousMap.toLp 2 (volume : Measure UnitTorus) ℝ f‖^2

theorem energy_eq (f : C(UnitTorus,ℝ)) : energy f = ∫ x, f x ^ 2 := by
  unfold energy
  rw [realL2_norm_sq_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (volume : Measure UnitTorus) f]
    with x hx
  rw [hx]

theorem reduced (u : ℝ) (y : UnitTorus) (f : C(UnitTorus,ℝ)) :
    energy (cutoff u y*f) ≤ energy f := by
  rw [energy_eq,energy_eq]
  refine integral_mono (((cutoff u y*f).continuous.pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))
    ((f.continuous.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) ?_
  intro x
  simp only [ContinuousMap.mul_apply,mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (cutoff_range u x y).1 (cutoff_range u x y).2)

theorem discarded {κ r M : ℝ} (hk : 0 < κ) (hr : 0 < r)
    (y : UnitTorus) (f : C(UnitTorus,ℝ)) (hf : ‖f‖ ≤ M/r^2) :
    energy (f-cutoff (κ*r) y*f) ≤ (8*κ)^4*M^2 := by
  let A := Metric.ball y (4*(κ*r))
  have hA : MeasurableSet A := Metric.isOpen_ball.measurableSet
  have hu : 0 < κ*r := mul_pos hk hr
  rw [energy_eq]
  calc
    _ ≤ ∫ x, A.indicator (fun _ => (M/r^2)^2) x := by
      refine integral_mono (((f-cutoff (κ*r) y*f).continuous.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) ((integrable_const _).indicator hA) ?_
      intro x
      simp only [ContinuousMap.sub_apply,ContinuousMap.mul_apply]
      by_cases hx : x ∈ A
      · rw [Set.indicator_of_mem hx,← one_sub_mul]
        have h₀ := cutoff_range (κ*r) x y
        have h₁ : |f x| ≤ M/r^2 := (f.norm_coe_le_norm x).trans hf
        rw [← sq_abs]
        refine pow_le_pow_left₀ (abs_nonneg _) (le_trans ?_ h₁) 2
        rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr h₀.2)]
        exact mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ h₀.1)
      · rw [Set.indicator_of_not_mem hx,cutoff_one hu (le_of_not_gt hx),one_mul,sub_self]
        norm_num
    _ ≤ (2*(4*(κ*r)))^4*(M/r^2)^2 := by
      rw [integral_indicator_const _ hA,smul_eq_mul]
      exact mul_le_mul_of_nonneg_right (ball_upper _ (by positivity)) (sq_nonneg _)
    _ = _ := by field_simp; ring

end Critical.Shield.Alarm.OffBall

