import PAM4D.BridgeTransferSobolev
import PAM4D.WholeGaussianSobolev

/-! Borel real/imaginary weighted Fourier realization of an actual kernel. -/

open Filter MeasureTheory Set
open scoped BigOperators ENNReal InnerProductSpace

noncomputable section

namespace PAM4D

set_option maxHeartbeats 1000000

abbrev BridgeH7 := Bool → WholeGaussianH7Part

private def bridgeFourierPhase (ξ : WholeFrequency9) (z : BridgeTransferSpaceTime) : ℝ :=
  2 * Real.pi * (ξ 0 * z.1 + (∑ j : Fin 4, ξ ((Fin.castAdd 4 j).succ) * z.2.1 j) +
    ∑ j : Fin 4, ξ ((Fin.natAdd 4 j).succ) * z.2.2 j)

private def bridgeFourierFactor (ξ : WholeFrequency9) (z : BridgeTransferSpaceTime) : ℂ :=
  Complex.exp (-(bridgeFourierPhase ξ z : ℂ) * Complex.I)

private theorem bridgeFourierFactor_measurable :
    Measurable (Function.uncurry bridgeFourierFactor) := by
  have hξ (i : Fin 9) : Continuous (fun ξ : WholeFrequency9 => ξ i) :=
    (continuous_apply i).comp (PiLp.continuous_equiv 2 _)
  unfold Function.uncurry bridgeFourierFactor bridgeFourierPhase
  fun_prop

theorem bridgeTransferFourier_measurable_family {Ω : Type*} [MeasurableSpace Ω]
    {f : Ω → BridgeTransferSpaceTime → ℂ} (hf : Measurable (Function.uncurry f)) :
    Measurable (fun z : Ω × WholeFrequency9 => bridgeTransferFourier (f z.1) z.2) := by
  change Measurable (fun z : Ω × WholeFrequency9 => ∫ x, bridgeFourierFactor z.2 x * f z.1 x)
  have h : Measurable (fun z : (Ω × WholeFrequency9) × BridgeTransferSpaceTime =>
      bridgeFourierFactor z.1.2 z.2 * f z.1.1 z.2) :=
    (bridgeFourierFactor_measurable.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).mul
      (hf.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  exact h.stronglyMeasurable.integral_prod_right'.measurable

def bridgeWeightedFourierPart (f : BridgeTransferSpaceTime → ℂ) (im : Bool)
    (ξ : WholeFrequency9) : ℝ :=
  wholeGaussianH7Weight ξ * (if im then (bridgeTransferFourier f ξ).im else (bridgeTransferFourier f ξ).re)

private theorem bridgeWeightedFourierPart_measurable_family {Ω : Type*} [MeasurableSpace Ω]
    {f : Ω → BridgeTransferSpaceTime → ℂ} (hf : Measurable (Function.uncurry f)) (im : Bool) :
    Measurable (fun z : Ω × WholeFrequency9 => bridgeWeightedFourierPart (f z.1) im z.2) := by
  have hw : Measurable (fun ξ : WholeFrequency9 => wholeGaussianH7Weight ξ) := by
    unfold wholeGaussianH7Weight negativeSobolevWeight
    fun_prop
  have hF := bridgeTransferFourier_measurable_family hf
  cases im
  · exact (hw.comp measurable_snd).mul (Complex.continuous_re.measurable.comp hF)
  · exact (hw.comp measurable_snd).mul (Complex.continuous_im.measurable.comp hF)

private theorem bridgeH7_squaredWeight_integrable :
    Integrable (negativeSobolevWeight (E := WholeFrequency9) 7) := by
  have hdim : Module.finrank ℝ WholeFrequency9 = 9 := finrank_euclideanSpace_fin
  simpa only [negativeSobolevWeight, show -(14 : ℝ) / 2 = -7 by norm_num] using
    integrable_rpow_neg_one_add_norm_sq (μ := (volume : Measure WholeFrequency9))
      (r := 14) (by rw [hdim]; norm_num)

private theorem bridgeTransferFourier_norm_le (f : BridgeTransferSpaceTime → ℂ) (ξ : WholeFrequency9) :
    ‖bridgeTransferFourier f ξ‖ ≤ ∫ z, ‖f z‖ := by
  change ‖∫ z, bridgeFourierFactor ξ z * f z‖ ≤ _
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  have h (z : BridgeTransferSpaceTime) : ‖bridgeFourierFactor ξ z‖ = 1 := by
    simp [bridgeFourierFactor, Complex.norm_exp, Complex.mul_re]
  simp_rw [norm_mul, h, one_mul]

private theorem bridgeTransferFourier_measurable_single (f : BridgeTransferSpaceTime → ℂ)
    (hm : Measurable f) : Measurable (bridgeTransferFourier f) := by
  have h : Measurable (fun z : WholeFrequency9 × BridgeTransferSpaceTime =>
      bridgeFourierFactor z.1 z.2 * f z.2) :=
    bridgeFourierFactor_measurable.mul (hm.comp measurable_snd)
  exact h.stronglyMeasurable.integral_prod_right'.measurable

private theorem bridgeH7_fourier_sq_integrable (f : BridgeTransferSpaceTime → ℂ)
    (hm : Measurable f) :
    Integrable (fun ξ => negativeSobolevWeight 7 ξ * ‖bridgeTransferFourier f ξ‖ ^ 2) := by
  have hx := bridgeTransferFourier_measurable_single f hm
  have hw : Measurable (negativeSobolevWeight (E := WholeFrequency9) 7) := by
    unfold negativeSobolevWeight
    fun_prop
  refine (bridgeH7_squaredWeight_integrable.mul_const ((∫ z, ‖f z‖) ^ 2)).mono'
    (hw.mul (hx.norm.pow_const 2)).aestronglyMeasurable ?_
  filter_upwards with ξ
  have hn : 0 ≤ negativeSobolevWeight 7 ξ := Real.rpow_nonneg (by positivity) _
  rw [Real.norm_of_nonneg (mul_nonneg hn (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (bridgeTransferFourier_norm_le f ξ) 2) hn

private theorem bridgeWeightedFourierPart_sq_le (f : BridgeTransferSpaceTime → ℂ) (im : Bool) (ξ : WholeFrequency9) :
    bridgeWeightedFourierPart f im ξ ^ 2 ≤ negativeSobolevWeight 7 ξ * ‖bridgeTransferFourier f ξ‖ ^ 2 := by
  have hn : 0 ≤ negativeSobolevWeight 7 ξ := Real.rpow_nonneg (by positivity) _
  rw [bridgeWeightedFourierPart, mul_pow, wholeGaussianH7Weight, Real.sq_sqrt hn]
  apply mul_le_mul_of_nonneg_left _ hn
  rw [← sq_abs]
  apply pow_le_pow_left₀ (abs_nonneg _)
  cases im
  · exact Complex.abs_re_le_norm _
  · exact Complex.abs_im_le_norm _

private theorem bridgeWeightedFourierPart_memLp (f : BridgeTransferSpaceTime → ℂ) (hm : Measurable f) (im : Bool) :
    MemLp (bridgeWeightedFourierPart f im) 2 (volume : Measure WholeFrequency9) := by
  have hx : Measurable (bridgeWeightedFourierPart f im) := by
    have hw : Measurable (fun ξ : WholeFrequency9 => wholeGaussianH7Weight ξ) := by
      unfold wholeGaussianH7Weight negativeSobolevWeight
      fun_prop
    have hf := bridgeTransferFourier_measurable_single f hm
    cases im
    · exact hw.mul (Complex.continuous_re.measurable.comp hf)
    · exact hw.mul (Complex.continuous_im.measurable.comp hf)
  apply (memLp_two_iff_integrable_sq hx.aestronglyMeasurable).mpr
  refine (bridgeH7_fourier_sq_integrable f hm).mono' (hx.pow_const 2).aestronglyMeasurable ?_
  filter_upwards with ξ
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact bridgeWeightedFourierPart_sq_le f im ξ

/-- Fourier element for a measurable physical kernel. Both components
use the same frequency weight as the Gaussian limit. -/
def bridgeH7Element (f : BridgeTransferSpaceTime → ℂ) : BridgeH7 := by
  classical
  exact fun im => if h : MemLp (bridgeWeightedFourierPart f im) 2 (volume : Measure WholeFrequency9)
    then h.toLp _ else 0

theorem bridgeH7Element_measurable {Ω : Type*} [MeasurableSpace Ω]
    {f : Ω → BridgeTransferSpaceTime → ℂ} (hf : Measurable (Function.uncurry f)) :
    Measurable (fun ω => bridgeH7Element (f ω)) := by
  apply measurable_pi_lambda
  intro im
  have hm (ω : Ω) : Measurable (f ω) := hf.comp (measurable_const.prodMk measurable_id)
  simpa only [bridgeH7Element, dif_pos (bridgeWeightedFourierPart_memLp _ (hm _) _)] using
    measurable_realL2_of_kernel (bridgeWeightedFourierPart_measurable_family hf im)
      (fun ω => bridgeWeightedFourierPart_memLp (f ω) (hm ω) im)

theorem bridgeH7Element_coe (f : BridgeTransferSpaceTime → ℂ) (hm : Measurable f) (im : Bool) :
    ⇑(bridgeH7Element f im) =ᵐ[volume] bridgeWeightedFourierPart f im := by
  rw [bridgeH7Element, dif_pos (bridgeWeightedFourierPart_memLp f hm im)]
  exact MemLp.coeFn_toLp _

theorem bridgeH7Element_norm_le (f : BridgeTransferSpaceTime → ℂ) (hm : Measurable f) :
    ‖bridgeH7Element f‖ ≤ bridgeTransferH7Norm f := by
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun im => ?_
  have hM := bridgeWeightedFourierPart_memLp f hm im
  have hi := (memLp_two_iff_integrable_sq hM.aestronglyMeasurable).mp hM
  have hNorm : ‖bridgeH7Element f im‖ ^ 2 = ∫ ξ, bridgeWeightedFourierPart f im ξ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [bridgeH7Element_coe f hm im] with ξ hξ
    simp [hξ, pow_two]
  apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  change ‖bridgeH7Element f im‖ ^ 2 ≤
    (Real.sqrt (∫ ξ, negativeSobolevWeight 7 ξ * ‖bridgeTransferFourier f ξ‖ ^ 2)) ^ 2
  rw [hNorm, Real.sq_sqrt]
  · exact integral_mono hi (bridgeH7_fourier_sq_integrable f hm) (bridgeWeightedFourierPart_sq_le f im)
  · exact integral_nonneg (fun _ => mul_nonneg (Real.rpow_nonneg (by positivity) _) (sq_nonneg _))

theorem bridgeH7Element_sub {f g : BridgeTransferSpaceTime → ℂ} (hmf : Measurable f) (hmg : Measurable g)
    (hf : Integrable f) (hg : Integrable g) :
    bridgeH7Element (f - g) = bridgeH7Element f - bridgeH7Element g := by
  ext im : 1
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (bridgeH7Element f im) (bridgeH7Element g im),
    bridgeH7Element_coe f hmf im, bridgeH7Element_coe g hmg im,
    bridgeH7Element_coe (f - g) (hmf.sub hmg) im] with ξ hd hF hG hDiff
  change bridgeH7Element (f - g) im ξ = (bridgeH7Element f im - bridgeH7Element g im) ξ
  rw [hd, Pi.sub_apply, hF, hG, hDiff]
  have hFourier : bridgeTransferFourier (f - g) ξ = bridgeTransferFourier f ξ - bridgeTransferFourier g ξ := by
    have hInt (u : BridgeTransferSpaceTime → ℂ) (hu : Integrable u) :
        Integrable (fun x => bridgeFourierFactor ξ x * u x) := by
      refine hu.norm.mono' ?_ (.of_forall fun x => ?_)
      · exact (((bridgeFourierFactor_measurable.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mul
          hu.aestronglyMeasurable)
      · simp [norm_mul, bridgeFourierFactor, Complex.norm_exp, Complex.mul_re]
    change (∫ x, bridgeFourierFactor ξ x * (f x - g x)) = _
    simp_rw [mul_sub]
    exact integral_sub (hInt f hf) (hInt g hg)
  cases im <;> simp [bridgeWeightedFourierPart, hFourier, Complex.sub_re, Complex.sub_im, mul_sub]

end PAM4D
