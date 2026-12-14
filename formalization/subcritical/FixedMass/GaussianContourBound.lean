import FixedMass.GaussianContourLipschitz
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Probability.Distributions.Gaussian

/-! Quantitative Gaussian and contour factors in v9, §§10.3–10.4. -/

open MeasureTheory ProbabilityTheory Set
open scoped Interval NNReal

noncomputable section
namespace FixedMass

theorem hasDerivAt_centeredGaussianPDFReal (v : ℝ≥0) (t : ℝ) :
    HasDerivAt (gaussianPDFReal 0 v)
      ((-t / (v : ℝ)) * gaussianPDFReal 0 v t) t := by
  have hExp : HasDerivAt (fun x : ℝ ↦ -x ^ 2 / (2 * (v : ℝ))) (-t / (v : ℝ)) t := by
    convert ((hasDerivAt_id t).pow 2).neg.div_const (2 * (v : ℝ)) using 1
    simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
    by_cases hv : (v : ℝ) = 0
    · simp [hv]
    · field_simp
      ring
  rw [gaussianPDFReal_def]
  simp only [sub_zero]
  convert hExp.exp.const_mul (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ using 1
  ring

theorem abs_deriv_centeredGaussianPDFReal (v : ℝ≥0) (t : ℝ) :
    |deriv (gaussianPDFReal 0 v) t| = gaussianPDFReal 0 v t * (|t| / (v : ℝ)) := by
  rw [(hasDerivAt_centeredGaussianPDFReal v t).deriv, abs_mul, abs_div, abs_neg,
    abs_of_nonneg v.coe_nonneg, abs_of_nonneg (gaussianPDFReal_nonneg 0 v t), mul_comm]

/-- Quantitative contour estimate using a uniform bound near the
real axis and a reciprocal-height bound away from it. The error
`E` can include truncation and the exceptional score terms. -/
theorem norm_gaussian_contour_cutoff_le (Z Z₁ : ℂ) (R : ℝ → ℂ)
    {a U V E : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1)
    (hIdentity : Z = Z₁ + Complex.I * ∫ y in Ioc (0 : ℝ) 1, R y)
    (hInt : IntervalIntegrable R volume 0 1)
    (hSmall : ∀ y ∈ Ioo (0 : ℝ) a, ‖R y‖ ≤ U + E)
    (hLarge : ∀ y ∈ Ioo a (1 : ℝ), ‖R y‖ ≤ V * y⁻¹ + E) :
    ‖Z‖ ≤ ‖Z₁‖ + (a * U + V * Real.log (a⁻¹) + E) := by
  have hnorm := hInt.norm
  have h₀ := hnorm.mono_set (show uIcc (0 : ℝ) a ⊆ uIcc 0 1 by
    rw [uIcc_of_le ha.le, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc_right ha₁)
  have h₁ := hnorm.mono_set (show uIcc a (1 : ℝ) ⊆ uIcc 0 1 by
    rw [uIcc_of_le ha₁, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc_left ha.le)
  have hInv : IntervalIntegrable (fun y : ℝ ↦ y⁻¹) volume a 1 :=
    (continuousOn_id.inv₀ fun y hy ↦ (ha.trans_le (by
      rw [uIcc_of_le ha₁] at hy
      exact hy.1)).ne').intervalIntegrable
  have h₀bound : (∫ y in (0 : ℝ)..a, ‖R y‖) ≤ a * (U + E) := by
    have h := intervalIntegral.integral_mono_on_of_le_Ioo ha.le h₀
      (intervalIntegrable_const (c := U + E)) hSmall
    simpa [intervalIntegral.integral_const, smul_eq_mul, mul_add] using h
  have h₁bound : (∫ y in a..1, ‖R y‖) ≤ V * Real.log (a⁻¹) + (1 - a) * E := by
    have h := intervalIntegral.integral_mono_on_of_le_Ioo ha₁ h₁
      ((hInv.const_mul V).add intervalIntegrable_const) hLarge
    simpa [intervalIntegral.integral_add (hInv.const_mul V) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, integral_inv_of_pos ha zero_lt_one,
      intervalIntegral.integral_const, smul_eq_mul] using h
  have hNorm : ‖∫ y in Ioc (0 : ℝ) 1, R y‖ ≤ ∫ y in (0 : ℝ)..1, ‖R y‖ := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    exact norm_integral_le_integral_norm _
  rw [hIdentity]
  calc
    _ ≤ ‖Z₁‖ + ‖∫ y in Ioc (0 : ℝ) 1, R y‖ := by
      simpa only [norm_mul, Complex.norm_I, one_mul] using
        norm_add_le Z₁ (Complex.I * ∫ y in Ioc (0 : ℝ) 1, R y)
    _ ≤ ‖Z₁‖ + ∫ y in (0 : ℝ)..1, ‖R y‖ := add_le_add_left hNorm _
    _ ≤ _ := by
      rw [← intervalIntegral.integral_add_adjacent_intervals h₀ h₁]
      have h := add_le_add h₀bound h₁bound
      linear_combination h

/-- The specific cutoff in the manuscript contributes (10 L) in
the exponential-height part of the transfer estimate. -/
theorem norm_gaussian_contour_exponential_cutoff_le (Z Z₁ : ℂ) (R : ℝ → ℂ)
    {L U V E : ℝ} (hL : 0 ≤ L)
    (hIdentity : Z = Z₁ + Complex.I * ∫ y in Ioc (0 : ℝ) 1, R y)
    (hInt : IntervalIntegrable R volume 0 1)
    (hSmall : ∀ y ∈ Ioo (0 : ℝ) (Real.exp (-10 * L)), ‖R y‖ ≤ U + E)
    (hLarge : ∀ y ∈ Ioo (Real.exp (-10 * L)) (1 : ℝ), ‖R y‖ ≤ V * y⁻¹ + E) :
    ‖Z‖ ≤ ‖Z₁‖ + (Real.exp (-10 * L) * U + 10 * L * V + E) := by
  have h := norm_gaussian_contour_cutoff_le Z Z₁ R (Real.exp_pos _)
    (Real.exp_le_one_iff.mpr (by linarith)) hIdentity hInt hSmall hLarge
  rwa [Real.log_inv, Real.log_exp, show -(-10 * L) = 10 * L by ring, mul_comm V] at h

end FixedMass
