import PAM4D.AngularCutoffOscillation
import PAM4D.WeightedIntegralSecondMoment

/-!
# Second moments after actual time localization of a random line field
-/

open Filter Function MeasureTheory
open scoped ENNReal Topology FourierTransform

noncomputable section
namespace PAM4D

variable {Ω H : Type*} [MeasurableSpace Ω] {P : Measure Ω} [SFinite P]
variable [NormedAddCommGroup H] [NormedSpace ℂ H]
variable [MeasurableSpace H] [BorelSpace H]

/-- Localizing the inversion-line field in time preserves a common
second-moment bound. The factor is precisely the L¹ mass of the
normalized angular cutoff. -/
theorem localizedAngularConvolution_lintegral_sq_le (a : ℝ → ℂ) (ha : Measurable a)
    (F : Ω × ℝ → H) (hF : Measurable F) {B : ℝ≥0∞}
    (hB : ∀ τ, (∫⁻ ω, ENNReal.ofReal (‖F (ω,τ)‖ ^ 2) ∂P) ≤ B) (σ : ℝ) :
    (∫⁻ ω, ENNReal.ofReal (‖localizedAngularConvolution a (fun τ ↦ F (ω,τ)) σ‖ ^ 2) ∂P) ≤
      (∫⁻ τ, ENNReal.ofReal ‖((2 * Real.pi)⁻¹ : ℂ) * a (σ-τ)‖) ^ 2 * B := by
  let k (τ : ℝ) := ((2 * Real.pi)⁻¹ : ℂ) * a (σ-τ)
  have hk : Measurable k := (ha.comp (measurable_const.sub measurable_id)).const_mul _
  have h (ω : Ω) : localizedAngularConvolution a (fun τ ↦ F (ω,τ)) σ = ∫ τ, k τ • F (ω,τ) := by
    rw [localizedAngularConvolution, ← integral_smul]
    exact integral_congr_ae (.of_forall fun _ ↦ (mul_smul _ _ _).symm)
  simp_rw [h]
  exact weightedIntegral_lintegral_norm_sq_le k hk F hF hB

/-- In the same random field, differences of output frequencies are
controlled by the absolute mass of the translated cutoff difference. -/
theorem localizedAngularConvolution_sub_lintegral_sq_le (a : ℝ → ℂ) (ha : Measurable a)
    (F : Ω × ℝ → H) (hF : Measurable F) {B : ℝ≥0∞}
    (hB : ∀ τ, (∫⁻ ω, ENNReal.ofReal (‖F (ω,τ)‖ ^ 2) ∂P) ≤ B)
    (σ η : ℝ) (hσ : ∀ ω, Integrable (fun τ ↦ a (σ-τ) • F (ω,τ)))
    (hη : ∀ ω, Integrable (fun τ ↦ a (η-τ) • F (ω,τ))) :
    (∫⁻ ω, ENNReal.ofReal (‖localizedAngularConvolution a (fun τ ↦ F (ω,τ)) σ -
      localizedAngularConvolution a (fun τ ↦ F (ω,τ)) η‖ ^ 2) ∂P) ≤
      (∫⁻ τ, ENNReal.ofReal ‖((2 * Real.pi)⁻¹ : ℂ) * (a (σ-τ) - a (η-τ))‖) ^ 2 * B := by
  let k (τ : ℝ) := ((2 * Real.pi)⁻¹ : ℂ) * (a (σ-τ) - a (η-τ))
  have hk : Measurable k := ((ha.comp (measurable_const.sub measurable_id)).sub
    (ha.comp (measurable_const.sub measurable_id))).const_mul _
  have h (ω : Ω) : localizedAngularConvolution a (fun τ ↦ F (ω,τ)) σ -
      localizedAngularConvolution a (fun τ ↦ F (ω,τ)) η = ∫ τ, k τ • F (ω,τ) := by
    rw [localizedAngularConvolution, localizedAngularConvolution, ← smul_sub,
      ← integral_sub (hσ ω) (hη ω), ← integral_smul]
    exact integral_congr_ae (.of_forall fun τ ↦ by
      change (2 * (Real.pi : ℂ))⁻¹ • (a (σ - τ) • F (ω, τ) - a (η - τ) • F (ω, τ)) =
        k τ • F (ω, τ)
      rw [← sub_smul, ← mul_smul])
  simp_rw [h]
  exact weightedIntegral_lintegral_norm_sq_le k hk F hF hB

variable {ι J : Type*}

/-- Actual temporal localization turns a uniform bound on the raw
operator-mode variances into uniform mean-square equicontinuity.
The bound and modulus apply to all modes and cutoffs in the family. -/
theorem angularCutoff_uniform_random_moments {ψ : ℝ → ℂ} (hψ : ContDiff ℝ 2 ψ)
    (hSupp : HasCompactSupport ψ) (P : ι → Measure Ω) [∀ i, SFinite (P i)]
    (F : ι → J → Ω × ℝ → ℂ) (hF : ∀ i j, Measurable (F i j)) {B : ℝ≥0∞}
    (hB : B < ⊤) (hMom : ∀ i j τ, (∫⁻ ω, ENNReal.ofReal (‖F i j (ω,τ)‖ ^ 2) ∂P i) ≤ B)
    (hInt : ∀ i j ω σ, Integrable (fun τ ↦ angularFourier ψ (σ-τ) • F i j (ω,τ))) :
    let f (i : ι) (j : J) (ω : Ω) (σ : ℝ) :=
      localizedAngularConvolution (angularFourier ψ) (fun τ ↦ F i j (ω,τ)) σ
    ∃ D : ℝ≥0∞, D < ⊤ ∧ (∀ i j σ, (∫⁻ ω, ENNReal.ofReal (‖f i j ω σ‖ ^ 2) ∂P i) ≤ D) ∧
      ∀ δ > (0 : ℝ≥0∞), ∃ r > (0 : ℝ), ∀ i j σ η, dist σ η < r →
        (∫⁻ ω, ENNReal.ofReal (‖f i j ω σ - f i j ω η‖ ^ 2) ∂P i) ≤ δ := by
  intro f
  let a := angularFourier ψ
  let c : ℂ := (2 * Real.pi)⁻¹
  have hψI : Integrable ψ := hψ.continuous.integrable_of_hasCompactSupport hSupp
  have ha : Continuous a := by
    unfold a angularFourier
    exact (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hψI).comp
      (continuous_id.div_const _)
  have haI : Integrable a := angularFourier_integrable_of_contDiff_two hψ hSupp
  let D := (∫⁻ τ, ENNReal.ofReal ‖c * a τ‖) ^ 2 * B
  have hDI : (∫⁻ τ, ENNReal.ofReal ‖c * a τ‖) < ⊤ := by
    simpa only [ofReal_norm_eq_enorm] using (haI.const_mul c).hasFiniteIntegral
  refine ⟨D, ENNReal.mul_lt_top (ENNReal.pow_lt_top hDI) hB, ?_, ?_⟩
  · intro i j σ
    refine (localizedAngularConvolution_lintegral_sq_le (P := P i) a ha.measurable (F i j)
      (hF i j) (hMom i j) σ).trans_eq ?_
    rw [lintegral_sub_left_eq_self (fun τ ↦ ENNReal.ofReal ‖c * a τ‖) σ]
  · intro δ hδ
    let e (v : ℝ) := ENNReal.ofReal (‖c‖ * ∫ t : ℝ, ‖a (t + v) - a t‖) ^ 2 * B
    have hlim : Tendsto e (𝓝 0) (𝓝 0) := by
      have h := (angularFourier_translate_L1_tendsto_zero hψ hSupp).const_mul ‖c‖
      have hpow : Continuous (fun x : ℝ≥0∞ ↦ x ^ 2) := ENNReal.continuous_pow 2
      have h' := (ENNReal.continuous_mul_const hB.ne).continuousAt.tendsto.comp
        (hpow.continuousAt.tendsto.comp (ENNReal.continuous_ofReal.continuousAt.tendsto.comp h))
      simpa only [e, mul_zero, ENNReal.ofReal_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul] using h'
    obtain ⟨r, hr, hR⟩ := Metric.eventually_nhds_iff.mp (hlim.eventually_lt_const hδ)
    refine ⟨r, hr, fun i j σ η hση ↦ ?_⟩
    have hv : dist (σ-η) 0 < r := by simpa only [Real.dist_eq, sub_zero] using hση
    refine (localizedAngularConvolution_sub_lintegral_sq_le (P := P i) a ha.measurable (F i j)
      (hF i j) (hMom i j) σ η (fun ω ↦ hInt i j ω σ) (fun ω ↦ hInt i j ω η)).trans ?_
    have hEq : (∫⁻ τ, ENNReal.ofReal ‖c * (a (σ-τ) - a (η-τ))‖) =
        ENNReal.ofReal (‖c‖ * ∫ t : ℝ, ‖a (t + (σ-η)) - a t‖) := by
      calc
        _ = ∫⁻ τ, ENNReal.ofReal (‖c‖ * ‖a ((η-τ) + (σ-η)) - a (η-τ)‖) := by
          apply lintegral_congr
          intro τ
          rw [show (η-τ) + (σ-η) = σ-τ by ring, norm_mul]
        _ = _ := by
          rw [lintegral_sub_left_eq_self (fun t ↦ ENNReal.ofReal (‖c‖ * ‖a (t + (σ-η)) - a t‖)) η,
            ← integral_const_mul, ofReal_integral_eq_lintegral_ofReal]
          · have hAdd : Integrable (fun t ↦ a (t + (σ-η))) :=
              ((measurePreserving_add_right volume (σ-η)).integrable_comp haI.aestronglyMeasurable).mpr haI
            exact ((hAdd.sub haI).norm.const_mul ‖c‖)
          · exact .of_forall fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
    rw [hEq]
    exact (hR hv).le

end PAM4D
