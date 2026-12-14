import FixedMass.MeanRemainder
import FixedMass.BackwardMeanClockTransient

/-! Integrated covariance error with one bulk term, two microscopic
transients and the final-time backward transient. -/

open MeasureTheory
open scoped Interval

noncomputable section
namespace FixedMass

set_option maxHeartbeats 850000 in
theorem covarianceClock_integral_budget {S A B C D : ℝ} (hS : 0 ≤ S)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D) :
    (∫ s in (0 : ℝ)..S,A+B*Real.exp (-s)+C*Real.exp (-2*s)+D*Real.exp (-2*(S-s))) ≤
      A*S+B+C/2+D/2 := by
  have h₁ : Continuous (fun s : ℝ ↦ B*Real.exp (-s)) := by fun_prop
  have h₂ : Continuous (fun s : ℝ ↦ C*Real.exp (-2*s)) := by fun_prop
  have h₃ : Continuous (fun s : ℝ ↦ D*Real.exp (-2*(S-s))) := by fun_prop
  rw [intervalIntegral.integral_add
    (((continuous_const.add h₁).add h₂).intervalIntegrable _ _) (h₃.intervalIntegrable _ _),
    intervalIntegral.integral_add ((continuous_const.add h₁).intervalIntegrable _ _) (h₂.intervalIntegrable _ _),
    intervalIntegral.integral_add intervalIntegrable_const (h₁.intervalIntegrable _ _)]
  simp only [intervalIntegral.integral_const_mul,intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  have hb : (∫ s in (0 : ℝ)..S,Real.exp (-s)) ≤ 1 := by
    simpa only [neg_one_mul,sub_zero,inv_one] using integral_exp_forward_le (s := 0) (T := S) (α := 1) (by norm_num)
  have hc : (∫ s in (0 : ℝ)..S,Real.exp (-2*s)) ≤ (2:ℝ)⁻¹ := by
    simpa only [sub_zero] using integral_exp_forward_le (s := 0) (T := S) (α := 2) (by norm_num)
  have hd := integral_exp_decay_le (s := S) (α := 2) (by norm_num)
  linarith only [mul_le_mul_of_nonneg_left hb hB,mul_le_mul_of_nonneg_left hc hC,mul_le_mul_of_nonneg_left hd hD]

end FixedMass
