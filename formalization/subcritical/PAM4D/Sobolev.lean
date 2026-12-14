import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Function.L2Space

open MeasureTheory
open scoped FourierTransform

noncomputable section

namespace PAM4D

/-- Squared inhomogeneous negative Sobolev weight in Fourier coordinates. -/
def negativeSobolevWeight {E : Type*} [Norm E] (s : ℝ) (ξ : E) : ℝ :=
  (1 + ‖ξ‖ ^ 2) ^ (-s)

/-- The `L¹` to negative Sobolev estimate used for the Feynman–Kac error.
It applies to the actual Fourier transform with any exponent above half
the dimension, in particular `H⁻⁵` in nine variables. -/
theorem fourier_negativeSobolev_integral_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) < 2 * s) (f : E → ℂ) (hf : Integrable f) :
    Integrable (fun ξ => negativeSobolevWeight s ξ * ‖𝓕 f ξ‖ ^ 2) ∧
      (∫ ξ, negativeSobolevWeight s ξ * ‖𝓕 f ξ‖ ^ 2) ≤
        (∫ ξ : E, negativeSobolevWeight s ξ) * (∫ x, ‖f x‖) ^ 2 := by
  let M := ∫ x, ‖f x‖
  have hM : 0 ≤ M := integral_nonneg (fun _ => norm_nonneg _)
  have hWeight : Integrable (negativeSobolevWeight (E := E) s) := by
    have h := integrable_rpow_neg_one_add_norm_sq (μ := (volume : Measure E)) hs
    rw [show -(2 * s) / 2 = -s by ring] at h
    exact h
  have hbound (ξ : E) : ‖𝓕 f ξ‖ ≤ M := by
    rw [Real.fourierIntegral_eq']
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    unfold M
    apply integral_congr_ae
    filter_upwards with x
    rw [norm_smul, Complex.norm_exp]
    simp [Complex.mul_re]
  have hCont : Continuous (𝓕 f) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar continuous_inner hf
  have hInt : Integrable (fun ξ => negativeSobolevWeight s ξ * ‖𝓕 f ξ‖ ^ 2) := by
    refine (hWeight.mul_const (M ^ 2)).mono' ?_ ?_
    · have hw : Measurable (negativeSobolevWeight (E := E) s) := by
        unfold negativeSobolevWeight
        fun_prop
      exact (hw.mul (hCont.norm.measurable.pow_const 2)).aestronglyMeasurable
    · filter_upwards with ξ
      have hw : 0 ≤ negativeSobolevWeight s ξ := by unfold negativeSobolevWeight; positivity
      rw [Real.norm_of_nonneg (mul_nonneg hw (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hbound ξ) 2) hw
  refine ⟨hInt, ?_⟩
  calc
    _ ≤ ∫ ξ : E, negativeSobolevWeight s ξ * M ^ 2 := by
      apply integral_mono hInt (hWeight.mul_const (M ^ 2))
      intro ξ
      have hw : 0 ≤ negativeSobolevWeight s ξ := by unfold negativeSobolevWeight; positivity
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hbound ξ) 2) hw
    _ = _ := integral_mul_const _ _

/-- The weighted transform of an `L¹` kernel is an actual square-integrable
function in the negative Sobolev regime, including exponent five in dimension nine. -/
theorem fourier_negativeSobolev_memLp {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) < 2 * s) (f : E → ℂ) (hf : Integrable f) :
    MemLp (fun ξ => (negativeSobolevWeight (s / 2) ξ : ℂ) * 𝓕 f ξ) 2 := by
  have hw : Measurable (negativeSobolevWeight (E := E) (s / 2)) := by
    unfold negativeSobolevWeight
    fun_prop
  have hCont : Continuous (𝓕 f) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar continuous_inner hf
  have hm : Measurable (fun ξ => (negativeSobolevWeight (s / 2) ξ : ℂ) * 𝓕 f ξ) :=
    (Complex.continuous_ofReal.measurable.comp hw).mul hCont.measurable
  apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).2
  have heq (ξ : E) : ‖(negativeSobolevWeight (s / 2) ξ : ℂ) * 𝓕 f ξ‖ ^ 2 =
      negativeSobolevWeight s ξ * ‖𝓕 f ξ‖ ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by unfold negativeSobolevWeight; positivity), mul_pow]
    unfold negativeSobolevWeight
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), show -(s / 2) * ((2 : ℕ) : ℝ) = -s by
      push_cast; ring]
  simpa only [heq] using (fourier_negativeSobolev_integral_le hs f hf).1

end PAM4D
