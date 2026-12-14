import PAM4D.BridgeWeightedTransfer
import PAM4D.Sobolev

/-! Weighted whole-space transfer in continuous negative Sobolev coordinates. -/

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

noncomputable section

namespace PAM4D

abbrev BridgeTransferFrequency := EuclideanSpace ℝ (Fin 9)

private def bridgeTransferPhase (ξ : BridgeTransferFrequency) (z : BridgeTransferSpaceTime) : ℝ :=
  2 * Real.pi * (ξ 0 * z.1 + (∑ j : Fin 4, ξ ((Fin.castAdd 4 j).succ) * z.2.1 j) +
    ∑ j : Fin 4, ξ ((Fin.natAdd 4 j).succ) * z.2.2 j)

private theorem bridgeTransferPhase_measurable :
    Measurable (fun z : BridgeTransferFrequency × BridgeTransferSpaceTime => bridgeTransferPhase z.1 z.2) := by
  have hξ (i : Fin 9) : Continuous (fun ξ : BridgeTransferFrequency => ξ i) :=
    (continuous_apply i).comp (PiLp.continuous_equiv 2 _)
  unfold bridgeTransferPhase
  fun_prop

private def bridgeTransferOscillator (ξ : BridgeTransferFrequency) (z : BridgeTransferSpaceTime) : ℂ :=
  Complex.exp (-(bridgeTransferPhase ξ z : ℂ) * Complex.I)

private theorem bridgeTransferOscillator_norm (ξ : BridgeTransferFrequency) (z : BridgeTransferSpaceTime) :
    ‖bridgeTransferOscillator ξ z‖ = 1 := by
  rw [bridgeTransferOscillator, Complex.norm_exp]
  simp [Complex.mul_re]

/-- Continuous Fourier transform with the physical time, first endpoint,
and second endpoint coordinates in that order. -/
def bridgeTransferFourier (f : BridgeTransferSpaceTime → ℂ) (ξ : BridgeTransferFrequency) : ℂ :=
  ∫ z, bridgeTransferOscillator ξ z * f z

/-- The full isotropic negative Sobolev norm of the physical transfer error. -/
def bridgeTransferH7Norm (f : BridgeTransferSpaceTime → ℂ) : ℝ :=
  Real.sqrt (∫ ξ : BridgeTransferFrequency, negativeSobolevWeight 7 ξ * ‖bridgeTransferFourier f ξ‖ ^ 2)

private theorem bridgeTransferFourier_measurable (f : BridgeTransferSpaceTime → ℂ) (hf : Integrable f) :
    Measurable (bridgeTransferFourier f) := by
  let g := hf.aestronglyMeasurable.mk f
  have hg : Measurable g := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hPhase := Complex.continuous_ofReal.measurable.comp bridgeTransferPhase_measurable
  have hOsc : Measurable (fun z : BridgeTransferFrequency × BridgeTransferSpaceTime =>
      bridgeTransferOscillator z.1 z.2) :=
    Complex.continuous_exp.measurable.comp (hPhase.neg.mul measurable_const)
  have hInt : Measurable (bridgeTransferFourier g) :=
    (hOsc.mul (hg.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable
  have hEq : bridgeTransferFourier f = bridgeTransferFourier g := by
    funext ξ
    apply integral_congr_ae
    filter_upwards [hf.aestronglyMeasurable.ae_eq_mk] with z hz
    exact congrArg (bridgeTransferOscillator ξ z * ·) hz
  rwa [hEq]

theorem bridgeTransferH7Norm_le_L1 (f : BridgeTransferSpaceTime → ℂ) (hf : Integrable f) :
    bridgeTransferH7Norm f ≤ Real.sqrt (∫ ξ : BridgeTransferFrequency, negativeSobolevWeight 7 ξ) * ∫ z, ‖f z‖ := by
  let M := ∫ z, ‖f z‖
  have hM : 0 ≤ M := integral_nonneg (fun _ => norm_nonneg _)
  have hWeight : Integrable (negativeSobolevWeight (E := BridgeTransferFrequency) 7) := by
    have hdim : Module.finrank ℝ BridgeTransferFrequency = 9 := finrank_euclideanSpace_fin
    have h := integrable_rpow_neg_one_add_norm_sq (μ := (volume : Measure BridgeTransferFrequency))
      (r := 14) (by rw [hdim]; norm_num)
    simpa only [negativeSobolevWeight, show -(14 : ℝ) / 2 = -7 by norm_num] using h
  have hNon (ξ : BridgeTransferFrequency) : 0 ≤ negativeSobolevWeight 7 ξ := Real.rpow_nonneg (by positivity) _
  have hBound (ξ : BridgeTransferFrequency) : ‖bridgeTransferFourier f ξ‖ ≤ M := by
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    dsimp [M]
    simp_rw [norm_mul, bridgeTransferOscillator_norm, one_mul]
  have hMeasWt : Measurable (negativeSobolevWeight (E := BridgeTransferFrequency) 7) := by
    unfold negativeSobolevWeight
    fun_prop
  have hMeasF : AEStronglyMeasurable
      (fun ξ => negativeSobolevWeight 7 ξ * ‖bridgeTransferFourier f ξ‖ ^ 2) volume :=
    (hMeasWt.mul ((bridgeTransferFourier_measurable f hf).norm.pow_const 2)).aestronglyMeasurable
  have hInt : Integrable (fun ξ => negativeSobolevWeight 7 ξ * ‖bridgeTransferFourier f ξ‖ ^ 2) := by
    refine (hWeight.mul_const (M ^ 2)).mono' hMeasF ?_
    filter_upwards with ξ
    rw [Real.norm_of_nonneg (mul_nonneg (hNon ξ) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hBound ξ) 2) (hNon ξ)
  have hEst : (∫ ξ, negativeSobolevWeight 7 ξ * ‖bridgeTransferFourier f ξ‖ ^ 2) ≤
      (∫ ξ : BridgeTransferFrequency, negativeSobolevWeight 7 ξ) * M ^ 2 := by
    rw [← integral_mul_const]
    exact integral_mono hInt (hWeight.mul_const (M ^ 2)) fun ξ =>
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hBound ξ) 2) (hNon ξ)
  exact (Real.sqrt_le_sqrt hEst).trans_eq (by rw [Real.sqrt_mul (integral_nonneg hNon), Real.sqrt_sq hM])

/-- The normalized error of the growing periodic and unbounded Euclidean
Dyson kernels tends to zero in the weighted physical (H^{-7}) norm. -/
theorem bridgeTransferWeightedCutoff_H7_normalized_small {A b α p τ T : ℝ} (hA : 0 ≤ A) (hb : 0 ≤ b)
    (hα : 0 < α) (hp : 1 < p) (hτ : 0 < τ) (hT : 0 < T)
    (χ : ℝ → ℝ) (hχ : Measurable χ) (hχI : Integrable χ) (hSupport : ∀ t, t ∉ Icc τ T → χ t = 0)
    (coupling : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ (U : PAMTorus (bridgeGrowingPeriod ε) → ℂ) (V : Space4 → ℂ), Measurable U → Measurable V →
        (∀ z, ‖U z‖ ≤ A * bridgeGrowingPeriod ε) → (∀ z, ‖V z‖ ≤ A * bridgeGrowingPeriod ε + b * ‖z‖) →
        (∀ z, ‖z‖ < bridgeGrowingPeriod ε / 8 → U (torusProjection4 (bridgeGrowingPeriod ε) z) = V z) →
          (Real.sqrt |Real.log ε| / |coupling|) * bridgeTransferH7Norm (bridgeTransferWeightedCutoff α p χ U V) < δ := by
  obtain ⟨C, hC, c, hc, hL1⟩ := bridgeTransferWeightedCutoff_L1_bound hA hb hα hp hτ hT χ hχ hχI hSupport
  let B := Real.sqrt (∫ ξ : BridgeTransferFrequency, negativeSobolevWeight 7 ξ)
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hNorm : Tendsto (fun ε : ℝ => (Real.sqrt |Real.log ε| / |coupling|) *
      (B * (C * (Real.exp (-c * ε ^ (-(4 : ℝ))) + Real.exp (-c * ε ^ (-(2 * p))))))) (𝓝[>] 0) (𝓝 0) := by
    convert (tendsto_normalized_fk_error coupling hc hp).const_mul (B * C) using 1
    · ext ε
      ring
    · simp
  filter_upwards [hL1, (tendsto_order.1 hNorm).2 δ hδ] with ε hBound hε
  intro U V hUm hVm hU hV hEq
  obtain ⟨hI, hL⟩ := hBound U V hUm hVm hU hV hEq
  have hH := (bridgeTransferH7Norm_le_L1 _ hI).trans (mul_le_mul_of_nonneg_left hL hB)
  exact (mul_le_mul_of_nonneg_left hH (div_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))).trans_lt hε

end PAM4D
