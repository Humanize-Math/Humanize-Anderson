import Critical.AnnulusFreeLinear

/-! A variance-sensitive bound for the contribution of one summand. -/
noncomputable section
namespace Critical.Tangent.FreeSum
open MeasureTheory ProbabilityTheory
open scoped ENNReal
set_option maxHeartbeats 420000
variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {X Y S : Ω → ℝ} {M T B D E : ℝ} {F : ι → Ω → ℝ}

def varianceCost : ℝ := 127 * 2^126

theorem varianceCost_large : 1 ≤ varianceCost :=
  one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num))

theorem varianceCost_pos : 0 < varianceCost := zero_lt_one.trans_le varianceCost_large

private theorem variance_diff {x s y : ℝ} (h : s-y=x) :
    x*s^127 - x*y^127 ≤ varianceCost * (x^128 + x^2*y^126) := by
  have hp := abs_pow_sub_pow_le s y 127
  rw [h] at hp
  have hu : max |s| |y| ≤ 2*max |x| |y| := by
    have hu := abs_add_le x y
    rw [show x+y=s by linarith only [h]] at hu
    exact max_le (by linarith only [hu,le_max_left |x| |y|,le_max_right |x| |y|])
      (by linarith only [abs_nonneg y,le_max_right |x| |y|])
  have hq : max |x| |y| ^ 126 ≤ x^126+y^126 := by
    rcases le_total |x| |y| with hs|hs
    · rw [max_eq_right hs,(show Even (126:ℕ) by decide).pow_abs]
      exact le_add_of_nonneg_left ((show Even (126:ℕ) by decide).pow_nonneg _)
    rw [max_eq_left hs,(show Even (126:ℕ) by decide).pow_abs]
    exact le_add_of_nonneg_right ((show Even (126:ℕ) by decide).pow_nonneg _)
  have hl := pow_le_pow_left₀ (le_max_of_le_left (abs_nonneg s)) hu 126
  rw [mul_pow] at hl
  have hv := hl.trans (mul_le_mul_of_nonneg_left hq (by positivity))
  rw [← mul_sub]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_left hp (abs_nonneg x)).trans ?_
  norm_num
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ |x| * 127)) (abs_nonneg x)).trans_eq ?_
  rw [← mul_assoc,← mul_assoc,← mul_assoc,← sq,sq_abs,varianceCost]
  ring

private theorem integrable_high (hx : MemLp X 128 μ) :
    Integrable (fun z => X z ^ 128) μ := by
  simpa only [Real.norm_eq_abs,(show Even (128:ℕ) by decide).pow_abs]
    using (show MemLp X ((128:ℕ):ℝ≥0∞) μ by norm_num;exact hx).integrable_norm_pow (by decide)

theorem variance_mixed (hx : MemLp X 128 μ) (hs : MemLp S 128 μ)
    (hy : MemLp Y 128 μ) (he : ∀ z, S z - Y z = X z)
    (hc : (∫ z, X z * Y z ^ 127 ∂μ) = 0) :
    (∫ z, X z * S z ^ 127 ∂μ) ≤
      varianceCost * (cost μ X ^ 128 + ∫ z, X z ^ 2 * Y z ^ 126 ∂μ) := by
  have h₁ := integrable_high hx
  have h₂ := (mixed hx hy).1
  have hp := integral_mono ((integrable_pair hx hs).sub (integrable_pair hx hy))
    ((h₁.add h₂).const_mul varianceCost) (fun z => variance_diff (he z))
  simp only [Pi.sub_apply,Pi.add_apply,integral_sub (integrable_pair hx hs)
    (integrable_pair hx hy),hc,sub_zero,integral_const_mul,integral_add h₁ h₂] at hp
  rwa [cost_power hx]

end Critical.Tangent.FreeSum
