import Critical.ClockDiagonalVariance

/-! A variance estimate with a genuinely fixed reference. Only the
weighted difference quotient needs to be small. -/
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Shot
open MeasureTheory ProbabilityTheory Filter Topology
set_option maxHeartbeats 420000

private theorem patch_exact_variance {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    [IsProbabilityMeasure μ] {x y z : Z → ℝ} (hx : MemLp x 2 μ) (hy : MemLp y 2 μ)
    (hz : MemLp z 2 μ) {t : ℝ} (ht : t ≠ 0) :
    variance y μ - variance z μ =
      2*t*(∫ s, (x s - ∫ r, x r ∂μ) * ((y s-z s)/t) ∂μ) +
        (variance (y-x) μ - variance (z-x) μ) := by
  let a := ∫ r, x r ∂μ
  have hi := hx.integrable (by norm_num)
  have hj := hy.integrable (by norm_num)
  have hk := hz.integrable (by norm_num)
  have h₀ : (fun s => 2*t*((x s-a)*((y s-z s)/t))) =
      fun s => (y s^2-z s^2)-((y s-x s)^2-(z s-x s)^2)-2*a*(y s-z s) := by
    funext s
    field_simp
    ring
  have h₁ := hy.integrable_sq.sub hz.integrable_sq
  have h₂ := (hy.sub hx).integrable_sq.sub (hz.sub hx).integrable_sq
  change _ = 2*t*(∫ s, (x s-a)*((y s-z s)/t) ∂μ) + _
  erw [← integral_const_mul,h₀,integral_sub (h₁.sub h₂) ((hj.sub hk).const_mul _),
    integral_sub h₁ h₂,integral_sub hy.integrable_sq hz.integrable_sq,
    integral_sub (hy.sub hx).integrable_sq (hz.sub hx).integrable_sq,
    integral_const_mul,integral_sub hj hk,variance_def' hy,variance_def' hz,
    variance_def' (hy.sub hx),variance_def' (hz.sub hx)]
  simp only [Pi.pow_apply,Pi.sub_apply,integral_sub hj hi,integral_sub hk hi,a]
  ring



theorem patch_variance {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    [IsProbabilityMeasure μ] {x y : Z → ℝ} (hx : MemLp x 2 μ) (hy : MemLp y 2 μ)
    {t ε M : ℝ} (ht : t ≠ 0) (hh : M*|t| ≤ ε)
    (hy' : (∫ z, ((y z-x z)/t)^2 ∂μ) ≤ M)
    (hm : |∫ z, (x z - ∫ r, x r ∂μ) * ((y z - x z)/t) ∂μ| ≤ ε) :
    |variance y μ - variance x μ| ≤ 3*ε*|t| := by
  have hh' : variance (y-x) μ ≤ ε*|t| := by
    refine (variance_le_expectation_sq (hy.sub hx).aestronglyMeasurable).trans ?_
    simp only [div_pow,integral_div] at hy'
    rw [div_le_iff₀ (sq_pos_of_ne_zero ht)] at hy'
    exact hy'.trans (by simpa only [mul_assoc,← sq,sq_abs] using
      mul_le_mul_of_nonneg_right hh (abs_nonneg t))
  rw [patch_exact_variance hx hy hx ht,sub_self,variance_zero,sub_zero]
  refine (abs_add_le ..).trans ((add_le_add ?_ ?_).trans_eq
    (by ring : 2*|t| * ε+ε*|t| = 3*ε*|t|))
  · rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left hm (by positivity)
  rwa [abs_of_nonneg (variance_nonneg _ _)]

end Critical.Shield.Method.Vary.Gauge.Shot
