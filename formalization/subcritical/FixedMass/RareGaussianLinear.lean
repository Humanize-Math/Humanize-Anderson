import FixedMass.PhysicalInverseGaussian
import FixedMass.ScaleBudget

/-! The exact logarithmic moment-generating function of the linear
white-noise test in the initial-scale branch of v9, §5.1. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory
open scoped NNReal

noncomputable section
namespace FixedMass

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure X}

theorem whiteNoise_eval_gaussianLaw (W : WhiteNoiseLaw μ P) (f : Lp ℝ 2 μ) :
    P.map (W.evaluate f) = gaussianReal 0 (‖f‖ ^ 2).toNNReal := by
  apply Measure.ext_of_charFun
  funext t
  rw [← testedCharacteristic_eq_charFun (W.measurable_evaluate f), W.testedCharacteristic_evaluate,
    charFun_gaussianReal, centeredGaussianChar]
  congr 1
  push_cast
  simp [Real.toNNReal_of_nonneg (sq_nonneg ‖f‖), neg_div]

theorem whiteNoise_eval_log_mgf (W : WhiteNoiseLaw μ P) (f : Lp ℝ 2 μ) (a : ℝ) :
    Real.log (∫ sample, Real.exp (a * W.evaluate f sample) ∂P) = a ^ 2 * ‖f‖ ^ 2 / 2 := by
  have h := mgf_gaussianReal (X := W.evaluate f) (p := P) (whiteNoise_eval_gaussianLaw W f) a
  unfold mgf at h
  rw [h, Real.log_exp]
  rw [Real.coe_toNNReal _ (sq_nonneg ‖f‖)]
  ring

theorem normalized_whiteNoise_eval_log_mgf (W : WhiteNoiseLaw μ P) (f : Lp ℝ 2 μ)
    {L z : ℝ} (hL : 0 < L) (hz : 0 < z) (θ g : ℝ) :
    Real.log (∫ sample, Real.exp (θ * L * z * (g * W.evaluate f sample)) ∂P) / (L * z ^ 2) =
      θ ^ 2 / 2 * (L * g ^ 2) * ‖f‖ ^ 2 := by
  simp_rw [← mul_assoc]
  rw [whiteNoise_eval_log_mgf]
  field_simp [hL.ne', hz.ne']
  ring

theorem normalized_microscopic_gaussian_log_mgf_le (W : WhiteNoiseLaw μ P) (f : Lp ℝ 2 μ)
    {ε strength z B : ℝ} (hε : 0 < ε) (hε₁ : ε < 1) (hz : 0 < z)
    (hf : ‖f‖ ≤ B) (θ : ℝ) :
    Real.log (∫ sample, Real.exp (θ * logCutoff ε * z *
      (coupling strength ε * W.evaluate f sample)) ∂P) / (logCutoff ε * z ^ 2) ≤
      θ ^ 2 / 2 * strength ^ 2 * B ^ 2 := by
  have hL := logCutoff_pos hε hε₁
  rw [normalized_whiteNoise_eval_log_mgf W f hL hz]
  have hG : logCutoff ε * coupling strength ε ^ 2 = strength ^ 2 := by
    rw [coupling, div_pow, Real.sq_sqrt hL.le]
    field_simp [hL.ne']
  rw [hG]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hf 2)
    (mul_nonneg (div_nonneg (sq_nonneg _) (by norm_num)) (sq_nonneg _))

end FixedMass
