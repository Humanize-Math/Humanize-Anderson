import PAM4D.PeriodLiftBridgeNorm

/-! Weighted periodic Fourier lift on the full compact H⁻⁷ space.
The output uses the whole-space BridgeH7 realization. -/

open Filter Function MeasureTheory
open scoped BigOperators ENNReal SchwartzMap InnerProductSpace

noncomputable section

namespace PAM4D

abbrev CompactTimeH7 := Lp ℂ 2 torusResidualFrequencyMeasure

def periodLiftSpectralInput (a : TorusResidualFrequency → ℂ) (σ : ℝ) (k : Grid 8) : ℂ :=
  a (σ,periodLiftOperatorGridEquiv.symm k)

private theorem periodLiftSpectralInput_energy (a : TorusResidualFrequency → ℂ)
    (ha : Measurable a) :
    (∫⁻ σ : ℝ, ∑' k, ENNReal.ofReal (‖periodLiftSpectralInput a σ k‖ ^ 2)) =
      ∫⁻ z, ENNReal.ofReal (‖a z‖ ^ 2) ∂torusResidualFrequencyMeasure := by
  rw [torusResidualFrequencyMeasure, lintegral_prod _ (ha.norm.pow_const 2).ennreal_ofReal.aemeasurable]
  apply lintegral_congr
  intro σ
  rw [lintegral_count]
  exact periodLiftOperatorGridEquiv.symm.tsum_eq
    (fun kl : Grid 4 × Grid 4 => ENNReal.ofReal (‖a (σ,kl)‖ ^ 2))

private theorem periodLiftSourceEnergy_lt_top {a : TorusResidualFrequency → ℂ}
    (h : MemLp a 2 torusResidualFrequencyMeasure) :
    (∫⁻ z, ENNReal.ofReal (‖a z‖ ^ 2) ∂torusResidualFrequencyMeasure) < ∞ :=
  (lintegral_mono fun z => Real.ofReal_le_enorm (‖a z‖ ^ 2)).trans_lt
    (hasFiniteIntegral_iff_enorm.mp ((memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h).hasFiniteIntegral)

theorem periodLiftSpectralInput_ae_summable {a : TorusResidualFrequency → ℂ}
    (ha : Measurable a) (hLp : MemLp a 2 torusResidualFrequencyMeasure) :
    ∀ᵐ σ ∂(volume : Measure ℝ), Summable (fun k => ‖periodLiftSpectralInput a σ k‖ ^ 2) := by
  have hM (k : Grid 8) : Measurable (fun σ => ENNReal.ofReal (‖periodLiftSpectralInput a σ k‖ ^ 2)) :=
    ((ha.comp (measurable_id.prodMk measurable_const)).norm.pow_const 2).ennreal_ofReal
  have hE := periodLiftSourceEnergy_lt_top hLp
  have hE' : (∫⁻ σ : ℝ, ∑' k, ENNReal.ofReal (‖periodLiftSpectralInput a σ k‖ ^ 2)) < ∞ := by
    rw [periodLiftSpectralInput_energy a ha]
    exact hE
  filter_upwards [ae_lt_top (Measurable.ennreal_tsum hM) hE'.ne] with σ hσ
  simpa only [ENNReal.toReal_ofReal (sq_nonneg _)] using ENNReal.summable_toReal hσ.ne

private def periodLiftBridgeFactor (ξ : WholeFrequency9) : ℝ :=
  wholeGaussianH7Weight ξ /
    ‖periodLiftH7Damp (periodLiftAngularFrequency ξ).1 (periodLiftAngularFrequency ξ).2‖

private theorem periodLiftH7Damp_complex_of_norm (σ : ℝ) (u : Coordinates 8) :
    ((‖periodLiftH7Damp σ u‖ : ℝ) : ℂ) = periodLiftH7Damp σ u := by
  unfold periodLiftH7Damp
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]

private theorem periodLiftH7Damp_norm_pos (σ : ℝ) (u : Coordinates 8) :
    0 < ‖periodLiftH7Damp σ u‖ := by
  unfold periodLiftH7Damp
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact pow_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by unfold periodLiftSpaceTimeBase bracketSq; positivity))) _

private theorem periodLiftBridgeFactor_measurable : Measurable periodLiftBridgeFactor := by
  have hW : Measurable wholeGaussianH7Weight := by
    unfold wholeGaussianH7Weight negativeSobolevWeight
    fun_prop
  exact hW.div (periodLiftH7Damp_measurable.norm.comp periodLiftAngularFrequency_measurable)

private theorem periodLiftBridgeFactor_sq_bound (ξ : WholeFrequency9) :
    periodLiftBridgeFactor ξ ^ 2 ≤ (2*Real.pi) ^ (14 : ℕ) := by
  unfold periodLiftBridgeFactor wholeGaussianH7Weight
  rw [div_pow, Real.sq_sqrt (by unfold negativeSobolevWeight; positivity)]
  apply (div_le_iff₀ (sq_pos_of_pos (periodLiftH7Damp_norm_pos _ _))).mpr
  exact periodLiftAngular_weight_compare ξ

def periodLiftBridgeSpectralCoord (L : ℝ) (η : Coordinates 8 → ℂ)
    (a : TorusResidualFrequency → ℂ) (ξ : WholeFrequency9) : ℂ :=
  (periodLiftBridgeFactor ξ : ℂ) * periodLiftH7Fourier L
    (periodLiftSpatialFourier η) (periodLiftSpectralInput a) (periodLiftAngularFrequency ξ)

/-- In the physical spectral lift, the compact Sobolev multiplier of
each input mode cancels before the final whole-space Sobolev multiplier. -/
theorem periodLiftBridgeSpectralCoord_damped_modes {L : ℝ} (hL : 0 < L)
    (η : Coordinates 8 → ℂ) (F : ℝ → Grid 8 → ℂ) (ξ : WholeFrequency9) :
    let a (z : TorusResidualFrequency) := periodLiftH7Damp z.1
      (gridPoint (2*Real.pi/L) (periodLiftOperatorGridEquiv z.2)) * F z.1 (periodLiftOperatorGridEquiv z.2)
    let p := periodLiftAngularFrequency ξ
    periodLiftBridgeSpectralCoord L η a ξ = (wholeGaussianH7Weight ξ : ℂ) *
      (((L⁻¹ ^ (4 : ℕ) : ℝ) : ℂ) * ∑' k,
        periodLiftSpatialFourier η (gridPoint (2*Real.pi/L) k-p.2) * F p.1 k) := by
  intro a p
  let W := periodLiftH7Damp p.1 p.2
  let G := periodLiftSpatialFourier η
  have hK (k : Grid 8) :
      periodLiftH7Kernel G p.1 p.2 (gridPoint (2*Real.pi/L) k) * periodLiftSpectralInput a p.1 k =
        W * (G (gridPoint (2*Real.pi/L) k-p.2) * F p.1 k) := by
    have hpos : 0 < Real.sqrt (periodLiftSpaceTimeBase p.1 (gridPoint (2*Real.pi/L) k)) := by
      apply Real.sqrt_pos.mpr
      unfold periodLiftSpaceTimeBase bracketSq
      positivity
    have hCast : (Real.sqrt (periodLiftSpaceTimeBase p.1 (gridPoint (2*Real.pi/L) k)) : ℂ) ≠ 0 := by
      exact_mod_cast hpos.ne'
    have hOut : (Real.sqrt (periodLiftSpaceTimeBase p.1 p.2) : ℂ) ≠ 0 := by
      have h : 0 < Real.sqrt (periodLiftSpaceTimeBase p.1 p.2) := by
        apply Real.sqrt_pos.mpr
        unfold periodLiftSpaceTimeBase bracketSq
        positivity
      exact_mod_cast h.ne'
    unfold periodLiftH7Kernel periodLiftSpectralInput W a periodLiftH7Damp
    simp only [Equiv.apply_symm_apply,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_inv]
    field_simp [hCast,hOut]
    ring
  have hS : Real.sqrt (L⁻¹ ^ (8 : ℕ)) = L⁻¹ ^ (4 : ℕ) := by
    rw [show L⁻¹ ^ (8 : ℕ) = (L⁻¹ ^ (4 : ℕ)) ^ (2 : ℕ) by rw [←pow_mul],Real.sqrt_sq (by positivity)]
  have hH : (periodLiftBridgeFactor ξ : ℂ) * W = (wholeGaussianH7Weight ξ : ℂ) := by
    have hW : ‖W‖ ≠ 0 := (periodLiftH7Damp_norm_pos p.1 p.2).ne'
    rw [← show (‖W‖ : ℂ) = W from periodLiftH7Damp_complex_of_norm p.1 p.2,← Complex.ofReal_mul]
    congr 1
    exact div_mul_cancel₀ _ hW
  unfold periodLiftBridgeSpectralCoord periodLiftH7Fourier
  change (periodLiftBridgeFactor ξ : ℂ) * ((Real.sqrt (L⁻¹ ^ (8 : ℕ)) : ℂ) *
    ∑' k, periodLiftH7Kernel G p.1 p.2 (gridPoint (2*Real.pi/L) k) * periodLiftSpectralInput a p.1 k) = _
  simp_rw [hK,← tsum_mul_left,hS]
  apply tsum_congr
  intro k
  rw [← hH]
  ring

private theorem periodLiftBridgeSpectralCoord_aemeasurable {L : ℝ} (hL : 1 ≤ L)
    (η : 𝓢(Coordinates 8, ℂ)) {a : TorusResidualFrequency → ℂ}
    (ha : Measurable a) (hLp : MemLp a 2 torusResidualFrequencyMeasure) :
    AEMeasurable (periodLiftBridgeSpectralCoord L η a) volume := by
  obtain ⟨A,hA,hG⟩ := periodLiftSpatialFourier_schwartz_decay (d := 9) (by decide) η
  have ham (k : Grid 8) : Measurable (fun σ => periodLiftSpectralInput a σ k) :=
    ha.comp (measurable_id.prodMk measurable_const)
  have hF := periodLiftH7Fourier_aemeasurable hL hA
    (periodLiftSpatialFourier_measurable η.continuous.measurable) hG ham
    (periodLiftSpectralInput_ae_summable ha hLp)
  exact (Complex.continuous_ofReal.measurable.comp periodLiftBridgeFactor_measurable).aemeasurable.mul
    (hF.comp_quasiMeasurePreserving periodLiftAngularFrequency_quasiMeasurePreserving)

/-- Uniform spectral energy bound for all compact H⁻⁷ elements, including
those that arise only as time distributions. -/
theorem periodLiftBridgeSpectralCoord_energy_bound (η : 𝓢(Coordinates 8, ℂ)) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ {L : ℝ}, 1 ≤ L → ∀ {a : TorusResidualFrequency → ℂ},
      Measurable a → MemLp a 2 torusResidualFrequencyMeasure →
      (∫⁻ ξ : WholeFrequency9, ENNReal.ofReal (‖periodLiftBridgeSpectralCoord L η a ξ‖ ^ 2)) ≤
        C * ∫⁻ z, ENNReal.ofReal (‖a z‖ ^ 2) ∂torusResidualFrequencyMeasure := by
  obtain ⟨B,hB,h⟩ := periodLiftH7Fourier_schwartz_energy_bound η
  let c := 2*Real.pi
  have hc : 0 < c := by dsimp [c]; positivity
  let D := ENNReal.ofReal (c^ (14 : ℕ)) * (ENNReal.ofReal (c^ (9 : ℕ)))⁻¹
  have hD₁ : (ENNReal.ofReal (c^ (9 : ℕ)))⁻¹ < ∞ :=
    ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr (pow_pos hc _))
  have hD : D < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hD₁
  refine ⟨D*B,ENNReal.mul_lt_top hD hB,?_⟩
  intro L hL a ha hLp
  obtain ⟨A,hA,hG⟩ := periodLiftSpatialFourier_schwartz_decay (d := 9) (by decide) η
  have ham (k : Grid 8) : Measurable (fun σ => periodLiftSpectralInput a σ k) :=
    ha.comp (measurable_id.prodMk measurable_const)
  have hs := periodLiftSpectralInput_ae_summable ha hLp
  let F := periodLiftH7Fourier L (periodLiftSpatialFourier η) (periodLiftSpectralInput a)
  let G (z : ℝ × Coordinates 8) := ENNReal.ofReal (‖F z‖ ^ 2)
  have hF := periodLiftH7Fourier_aemeasurable hL hA
    (periodLiftSpatialFourier_measurable η.continuous.measurable) hG ham hs
  have hGM : AEMeasurable G ((volume : Measure ℝ).prod volume) :=
    (hF.norm.pow_const 2).ennreal_ofReal
  have hpt (ξ : WholeFrequency9) :
      ENNReal.ofReal (‖periodLiftBridgeSpectralCoord L η a ξ‖ ^ 2) ≤
        ENNReal.ofReal (c^ (14 : ℕ)) * G (periodLiftAngularFrequency ξ) := by
    rw [← ENNReal.ofReal_mul (pow_nonneg hc.le _)]
    apply ENNReal.ofReal_le_ofReal
    change ‖(periodLiftBridgeFactor ξ : ℂ) * F (periodLiftAngularFrequency ξ)‖ ^ 2 ≤ _
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact mul_le_mul_of_nonneg_right (periodLiftBridgeFactor_sq_bound ξ) (sq_nonneg _)
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, periodLiftAngularFrequency_lintegral_ae hGM,
    ← mul_assoc, ← periodLiftSpectralInput_energy a ha]
  exact (mul_le_mul_left' (h L hL _ ham hs) D).trans_eq (by simp only [D,mul_assoc])

def periodLiftBridgeSpectralPart (L : ℝ) (η : Coordinates 8 → ℂ)
    (a : TorusResidualFrequency → ℂ) (im : Bool) (ξ : WholeFrequency9) : ℝ :=
  if im then (periodLiftBridgeSpectralCoord L η a ξ).im else (periodLiftBridgeSpectralCoord L η a ξ).re

private theorem periodLiftBridgeSpectralPart_abs_le (L : ℝ) (η : Coordinates 8 → ℂ)
    (a : TorusResidualFrequency → ℂ) (im : Bool) (ξ : WholeFrequency9) :
    |periodLiftBridgeSpectralPart L η a im ξ| ≤ ‖periodLiftBridgeSpectralCoord L η a ξ‖ := by
  cases im
  · exact Complex.abs_re_le_norm _
  · exact Complex.abs_im_le_norm _

private theorem periodLiftBridgeSpectralPart_aemeasurable {L : ℝ} (hL : 1 ≤ L)
    (η : 𝓢(Coordinates 8, ℂ)) {a : TorusResidualFrequency → ℂ}
    (ha : Measurable a) (hLp : MemLp a 2 torusResidualFrequencyMeasure) (im : Bool) :
    AEMeasurable (periodLiftBridgeSpectralPart L η a im) volume := by
  have h := periodLiftBridgeSpectralCoord_aemeasurable hL η ha hLp
  cases im
  · exact Complex.continuous_re.measurable.comp_aemeasurable h
  · exact Complex.continuous_im.measurable.comp_aemeasurable h

theorem periodLiftBridgeSpectralPart_memLp {L : ℝ} (hL : 1 ≤ L)
    (η : 𝓢(Coordinates 8, ℂ)) {a : TorusResidualFrequency → ℂ}
    (ha : Measurable a) (hLp : MemLp a 2 torusResidualFrequencyMeasure) (im : Bool) :
    MemLp (periodLiftBridgeSpectralPart L η a im) 2 volume := by
  have h := periodLiftBridgeSpectralPart_aemeasurable hL η ha hLp im
  apply (memLp_two_iff_integrable_sq h.aestronglyMeasurable).mpr
  refine ⟨(h.pow_const 2).aestronglyMeasurable,?_⟩
  simp only [HasFiniteIntegral, Real.enorm_of_nonneg (sq_nonneg _)]
  obtain ⟨C,hC,hE⟩ := periodLiftBridgeSpectralCoord_energy_bound η
  have hb (ξ : WholeFrequency9) : ENNReal.ofReal (periodLiftBridgeSpectralPart L η a im ξ ^ 2) ≤
      ENNReal.ofReal (‖periodLiftBridgeSpectralCoord L η a ξ‖ ^ 2) := by
    rw [← sq_abs]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (abs_nonneg _)
      (periodLiftBridgeSpectralPart_abs_le L η a im ξ) 2)
  exact ((lintegral_mono hb).trans (hE hL ha hLp)).trans_lt
    (ENNReal.mul_lt_top hC (periodLiftSourceEnergy_lt_top hLp))

def periodLiftBridgeSpectralElement {L : ℝ} (hL : 1 ≤ L)
    (η : 𝓢(Coordinates 8, ℂ)) {a : TorusResidualFrequency → ℂ}
    (ha : Measurable a) (hLp : MemLp a 2 torusResidualFrequencyMeasure) : BridgeH7 :=
  fun im => (periodLiftBridgeSpectralPart_memLp hL η ha hLp im).toLp (periodLiftBridgeSpectralPart L η a im)

theorem periodLiftBridgeSpectralElement_coe {L : ℝ} (hL : 1 ≤ L)
    (η : 𝓢(Coordinates 8, ℂ)) {a : TorusResidualFrequency → ℂ}
    (ha : Measurable a) (hLp : MemLp a 2 torusResidualFrequencyMeasure) (im : Bool) :
    ⇑(periodLiftBridgeSpectralElement hL η ha hLp im) =ᵐ[volume] periodLiftBridgeSpectralPart L η a im :=
  (periodLiftBridgeSpectralPart_memLp hL η ha hLp im).coeFn_toLp

theorem periodLiftBridgeSpectralElement_norm_bound (η : 𝓢(Coordinates 8, ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L : ℝ} (hL : 1 ≤ L) {a : TorusResidualFrequency → ℂ}
      (ha : Measurable a) (hLp : MemLp a 2 torusResidualFrequencyMeasure),
      ‖periodLiftBridgeSpectralElement hL η ha hLp‖ ≤ C * ‖hLp.toLp a‖ := by
  obtain ⟨C,hC,hE⟩ := periodLiftBridgeSpectralCoord_energy_bound η
  let D := Real.sqrt C.toReal
  refine ⟨D,Real.sqrt_nonneg _,?_⟩
  intro L hL a ha hLp
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mpr
  intro im
  let Y := periodLiftBridgeSpectralElement hL η ha hLp im
  let X := hLp.toLp a
  let g := periodLiftBridgeSpectralPart L η a im
  have hY : ‖Y‖^2 = (∫⁻ ξ, ENNReal.ofReal (g ξ ^ 2)).toReal := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def,
      ← integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => sq_nonneg _)
        ((periodLiftBridgeSpectralPart_aemeasurable hL η ha hLp im).pow_const 2).aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards [periodLiftBridgeSpectralElement_coe hL η ha hLp im] with ξ hξ
    change Y ξ * Y ξ = g ξ ^ 2
    rw [show Y ξ = g ξ from hξ, pow_two]
  have hX : (∫⁻ z, ENNReal.ofReal (‖a z‖ ^ 2) ∂torusResidualFrequencyMeasure).toReal = ‖X‖^2 := by
    rw [← complexL2_integral_norm_sq X, ← integral_eq_lintegral_of_nonneg_ae
      (.of_forall fun _ => sq_nonneg _) (ha.norm.pow_const 2).aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards [hLp.coeFn_toLp] with z hz
    rw [show X z = a z from hz]
  have hb (ξ : WholeFrequency9) : ENNReal.ofReal (g ξ ^ 2) ≤
      ENNReal.ofReal (‖periodLiftBridgeSpectralCoord L η a ξ‖ ^ 2) := by
    rw [← sq_abs]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (abs_nonneg _)
      (periodLiftBridgeSpectralPart_abs_le L η a im ξ) 2)
  have h := ENNReal.toReal_mono (ENNReal.mul_lt_top hC (periodLiftSourceEnergy_lt_top hLp)).ne
    ((lintegral_mono hb).trans (hE hL ha hLp))
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  change ‖Y‖^2 ≤ (D * ‖X‖)^2
  rw [hY, mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
  simpa only [ENNReal.toReal_mul, hX] using h

private theorem periodLiftSpectralInput_ae_eq {a b : TorusResidualFrequency → ℂ}
    (h : a =ᵐ[torusResidualFrequencyMeasure] b) :
    ∀ᵐ σ ∂(volume : Measure ℝ), ∀ k, periodLiftSpectralInput a σ k = periodLiftSpectralInput b σ k := by
  have h' := Measure.ae_ae_of_ae_prod (μ := (volume : Measure ℝ))
    (ν := (Measure.count : Measure (Grid 4 × Grid 4))) h
  filter_upwards [h'] with σ hσ k
  exact Measure.ae_count_iff.mp hσ (periodLiftOperatorGridEquiv.symm k)

theorem periodLiftBridgeSpectralCoord_congr (L : ℝ) (η : Coordinates 8 → ℂ)
    {a b : TorusResidualFrequency → ℂ} (h : a =ᵐ[torusResidualFrequencyMeasure] b) :
    periodLiftBridgeSpectralCoord L η a =ᵐ[volume] periodLiftBridgeSpectralCoord L η b := by
  have hF : ∀ᵐ z ∂((volume : Measure ℝ).prod (volume : Measure (Coordinates 8))),
      ∀ k, periodLiftSpectralInput a z.1 k = periodLiftSpectralInput b z.1 k :=
    Measure.quasiMeasurePreserving_fst.ae (periodLiftSpectralInput_ae_eq h)
  filter_upwards [periodLiftAngularFrequency_quasiMeasurePreserving.ae hF] with ξ hξ
  unfold periodLiftBridgeSpectralCoord periodLiftH7Fourier
  congr 2
  exact tsum_congr fun k => congrArg (_ * ·) (hξ k)

theorem periodLiftBridgeSpectralElement_congr {L : ℝ} (hL : 1 ≤ L)
    (η : 𝓢(Coordinates 8, ℂ)) {a b : TorusResidualFrequency → ℂ}
    (ha : Measurable a) (hb : Measurable b)
    (hA : MemLp a 2 torusResidualFrequencyMeasure) (hB : MemLp b 2 torusResidualFrequencyMeasure)
    (h : a =ᵐ[torusResidualFrequencyMeasure] b) :
    periodLiftBridgeSpectralElement hL η ha hA = periodLiftBridgeSpectralElement hL η hb hB := by
  ext im : 1
  apply Lp.ext
  filter_upwards [periodLiftBridgeSpectralElement_coe hL η ha hA im,
    periodLiftBridgeSpectralElement_coe hL η hb hB im,periodLiftBridgeSpectralCoord_congr L η h]
    with ξ h₁ h₂ hξ
  rw [h₁,h₂,periodLiftBridgeSpectralPart,periodLiftBridgeSpectralPart,hξ]

private theorem periodLiftBridgeSpectralCoord_add {L : ℝ} (hL : 1 ≤ L)
    (η : 𝓢(Coordinates 8, ℂ)) {a b : TorusResidualFrequency → ℂ}
    (ha : Measurable a) (hb : Measurable b)
    (hA : MemLp a 2 torusResidualFrequencyMeasure) (hB : MemLp b 2 torusResidualFrequencyMeasure) :
    periodLiftBridgeSpectralCoord L η (a+b) =ᵐ[volume]
      periodLiftBridgeSpectralCoord L η a + periodLiftBridgeSpectralCoord L η b := by
  have hPair : ∀ᵐ z ∂((volume : Measure ℝ).prod (volume : Measure (Coordinates 8))),
      Summable (fun k => ‖periodLiftSpectralInput a z.1 k‖ ^ 2) ∧
      Summable (fun k => ‖periodLiftSpectralInput b z.1 k‖ ^ 2) :=
    Measure.quasiMeasurePreserving_fst.ae
      ((periodLiftSpectralInput_ae_summable ha hA).and (periodLiftSpectralInput_ae_summable hb hB))
  obtain ⟨A,hA₀,hG⟩ := periodLiftSpatialFourier_schwartz_decay (d := 9) (by decide) η
  filter_upwards [periodLiftAngularFrequency_quasiMeasurePreserving.ae hPair] with ξ hξ
  let z := periodLiftAngularFrequency ξ
  let F (k : Grid 8) := periodLiftH7Kernel (periodLiftSpatialFourier η) z.1 z.2
    (gridPoint (2*Real.pi/L) k)
  have h₁ := (periodLiftH7Fourier_summable hL hA₀ hG z.1 z.2 hξ.1).of_norm
  have h₂ := (periodLiftH7Fourier_summable hL hA₀ hG z.1 z.2 hξ.2).of_norm
  change ((periodLiftBridgeFactor ξ : ℂ) * ((Real.sqrt (L⁻¹ ^ (8 : ℕ)) : ℂ) *
      ∑' k, F k * (periodLiftSpectralInput a z.1 k + periodLiftSpectralInput b z.1 k))) =
    (periodLiftBridgeFactor ξ : ℂ) * ((Real.sqrt (L⁻¹ ^ (8 : ℕ)) : ℂ) * ∑' k, F k * periodLiftSpectralInput a z.1 k) +
    (periodLiftBridgeFactor ξ : ℂ) * ((Real.sqrt (L⁻¹ ^ (8 : ℕ)) : ℂ) * ∑' k, F k * periodLiftSpectralInput b z.1 k)
  simp_rw [mul_add]
  rw [h₁.tsum_add h₂]
  ring

private theorem periodLiftBridgeSpectralCoord_smul (L : ℝ)
    (η : Coordinates 8 → ℂ) (c : ℝ) (a : TorusResidualFrequency → ℂ) :
    periodLiftBridgeSpectralCoord L η (c • a) = c • periodLiftBridgeSpectralCoord L η a := by
  funext ξ
  unfold periodLiftBridgeSpectralCoord periodLiftH7Fourier periodLiftSpectralInput
  simp only [Pi.smul_apply, Complex.real_smul]
  simp_rw [mul_left_comm _ (c : ℂ), tsum_mul_left]
  ring

theorem periodLiftBridgeSpectralElement_add {L : ℝ} (hL : 1 ≤ L)
    (η : 𝓢(Coordinates 8, ℂ)) {a b : TorusResidualFrequency → ℂ}
    (ha : Measurable a) (hb : Measurable b)
    (hA : MemLp a 2 torusResidualFrequencyMeasure) (hB : MemLp b 2 torusResidualFrequencyMeasure) :
    periodLiftBridgeSpectralElement hL η (ha.add hb) (hA.add hB) =
      periodLiftBridgeSpectralElement hL η ha hA + periodLiftBridgeSpectralElement hL η hb hB := by
  ext im : 1
  apply Lp.ext
  change _ =ᵐ[volume] ⇑(periodLiftBridgeSpectralElement hL η ha hA im +
    periodLiftBridgeSpectralElement hL η hb hB im)
  filter_upwards [periodLiftBridgeSpectralElement_coe hL η (ha.add hb) (hA.add hB) im,
    periodLiftBridgeSpectralElement_coe hL η ha hA im,
    periodLiftBridgeSpectralElement_coe hL η hb hB im,
    Lp.coeFn_add (periodLiftBridgeSpectralElement hL η ha hA im)
      (periodLiftBridgeSpectralElement hL η hb hB im),
    periodLiftBridgeSpectralCoord_add hL η ha hb hA hB] with ξ h₀ h₁ h₂ h₃ hξ
  rw [h₀,h₃,Pi.add_apply,h₁,h₂]
  unfold periodLiftBridgeSpectralPart
  cases im
  · exact congrArg Complex.re hξ
  · exact congrArg Complex.im hξ

theorem periodLiftBridgeSpectralElement_smul {L : ℝ} (hL : 1 ≤ L)
    (η : 𝓢(Coordinates 8, ℂ)) (c : ℝ) {a : TorusResidualFrequency → ℂ}
    (ha : Measurable a) (hA : MemLp a 2 torusResidualFrequencyMeasure) :
    periodLiftBridgeSpectralElement hL η (ha.const_smul c) (hA.const_smul c) =
      c • periodLiftBridgeSpectralElement hL η ha hA := by
  ext im : 1
  apply Lp.ext
  change _ =ᵐ[volume] ⇑(c • periodLiftBridgeSpectralElement hL η ha hA im)
  filter_upwards [periodLiftBridgeSpectralElement_coe hL η (ha.const_smul c) (hA.const_smul c) im,
    periodLiftBridgeSpectralElement_coe hL η ha hA im,
    Lp.coeFn_smul c (periodLiftBridgeSpectralElement hL η ha hA im)] with ξ h₀ h₁ h₂
  rw [h₀,h₂,Pi.smul_apply,h₁]
  unfold periodLiftBridgeSpectralPart
  rw [periodLiftBridgeSpectralCoord_smul]
  cases im <;> simp

private def periodLiftCanonicalRep (x : CompactTimeH7) : TorusResidualFrequency → ℂ :=
  (Lp.aestronglyMeasurable x).mk x

private theorem periodLiftCanonicalRep_ae (x : CompactTimeH7) : x =ᵐ[torusResidualFrequencyMeasure]
    periodLiftCanonicalRep x := (Lp.aestronglyMeasurable x).ae_eq_mk

private theorem periodLiftCanonicalRep_measurable (x : CompactTimeH7) : Measurable (periodLiftCanonicalRep x) :=
  (Lp.aestronglyMeasurable x).stronglyMeasurable_mk.measurable

private theorem periodLiftCanonicalRep_memLp (x : CompactTimeH7) :
    MemLp (periodLiftCanonicalRep x) 2 torusResidualFrequencyMeasure :=
  (memLp_congr_ae (periodLiftCanonicalRep_ae x)).mp (Lp.memLp x)

def periodLiftBridgeLinear (L : ℝ) (hL : 1 ≤ L) (η : 𝓢(Coordinates 8, ℂ)) :
    CompactTimeH7 →ₗ[ℝ] BridgeH7 where
  toFun x := periodLiftBridgeSpectralElement hL η (periodLiftCanonicalRep_measurable x) (periodLiftCanonicalRep_memLp x)
  map_add' x y := by
    have h : periodLiftCanonicalRep (x+y) =ᵐ[torusResidualFrequencyMeasure]
        periodLiftCanonicalRep x + periodLiftCanonicalRep y := by
      filter_upwards [periodLiftCanonicalRep_ae (x+y),Lp.coeFn_add x y,
        periodLiftCanonicalRep_ae x,periodLiftCanonicalRep_ae y] with z h₀ h₁ h₂ h₃
      rw [← h₀,h₁,Pi.add_apply,h₂,h₃,Pi.add_apply]
    exact (periodLiftBridgeSpectralElement_congr hL η _ _ _ _ h).trans
      (periodLiftBridgeSpectralElement_add hL η _ _ _ _)
  map_smul' c x := by
    have h : periodLiftCanonicalRep (c • x) =ᵐ[torusResidualFrequencyMeasure]
        c • periodLiftCanonicalRep x := by
      filter_upwards [periodLiftCanonicalRep_ae (c • x),Lp.coeFn_smul c x,
        periodLiftCanonicalRep_ae x] with z h₀ h₁ h₂
      rw [← h₀,h₁,Pi.smul_apply,h₂,Pi.smul_apply]
    exact (periodLiftBridgeSpectralElement_congr hL η _ _ _ _ h).trans
      (periodLiftBridgeSpectralElement_smul hL η c _ _)

theorem periodLiftBridgeLinear_uniform_bound (η : 𝓢(Coordinates 8, ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℝ) (hL : 1 ≤ L) (x : CompactTimeH7),
      ‖periodLiftBridgeLinear L hL η x‖ ≤ C * ‖x‖ := by
  obtain ⟨C,hC,h⟩ := periodLiftBridgeSpectralElement_norm_bound η
  refine ⟨C,hC,fun L hL x => ?_⟩
  have ht : (periodLiftCanonicalRep_memLp x).toLp (periodLiftCanonicalRep x) = x := by
    apply Lp.ext
    exact (periodLiftCanonicalRep_memLp x).coeFn_toLp.trans (periodLiftCanonicalRep_ae x).symm
  simpa only [ht] using h hL (periodLiftCanonicalRep_measurable x) (periodLiftCanonicalRep_memLp x)

/-- Uniformly bounded real-linear period lift into the whole-space H⁻⁷
Hilbert realization, for every period at least one. -/
def periodLiftBridgeOperator (L : ℝ) (hL : 1 ≤ L) (η : 𝓢(Coordinates 8, ℂ)) :
    CompactTimeH7 →L[ℝ] BridgeH7 :=
  (periodLiftBridgeLinear L hL η).mkContinuous (periodLiftBridgeLinear_uniform_bound η).choose
    ((periodLiftBridgeLinear_uniform_bound η).choose_spec.2 L hL)

theorem periodLiftBridgeOperator_toLp {L : ℝ} (hL : 1 ≤ L) (η : 𝓢(Coordinates 8, ℂ))
    {a : TorusResidualFrequency → ℂ} (ha : Measurable a)
    (hLp : MemLp a 2 torusResidualFrequencyMeasure) :
    periodLiftBridgeOperator L hL η (hLp.toLp a) = periodLiftBridgeSpectralElement hL η ha hLp := by
  let x := hLp.toLp a
  exact periodLiftBridgeSpectralElement_congr hL η
    (periodLiftCanonicalRep_measurable x) ha (periodLiftCanonicalRep_memLp x) hLp
    ((periodLiftCanonicalRep_ae x).symm.trans hLp.coeFn_toLp)

theorem periodLiftBridgeOperator_uniform_bound (η : 𝓢(Coordinates 8, ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℝ) (hL : 1 ≤ L), ‖periodLiftBridgeOperator L hL η‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := periodLiftBridgeLinear_uniform_bound η
  exact ⟨C,hC,fun L hL => (periodLiftBridgeOperator L hL η).opNorm_le_bound hC (h L hL)⟩

/-- Agreement of the full Fourier lift with literal weighted
periodization for time-integrably bounded physical kernels. -/
theorem periodLiftBridgeOperator_eq_bridgeH7Element {L : ℝ} [Fact (0 < L)] (hL : 1 ≤ L)
    (η : 𝓢(Coordinates 8, ℂ))
    {K : ℝ × (PAMTorus L × PAMTorus L) → ℂ} (hK : Measurable K)
    {M : ℝ → ℝ} (hM : ∀ t z, ‖K (t,z)‖ ≤ M t) (hI : Integrable M) :
    let F (t : ℝ) := torusOperatorKernelH5 hL (periodLiftTorusOperator hK hM t)
    let hF := (continuous_torusOperatorKernelH5 hL).comp_stronglyMeasurable
      (periodLiftTorusOperator_stronglyMeasurable hK hM)
    periodLiftBridgeOperator L hL η ((torusTimeH7Coord_memLp L hF
      (periodLiftTorusOperator_timeH5_integrable hL hK hM hI)).toLp (torusTimeH7Coord L F)) =
      bridgeH7Element (periodLiftTorusWeightedBridgeKernel L η K) := by
  intro F hF
  let a := torusTimeH7Coord L F
  let ha : Measurable a := torusTimeH7Coord_measurable L hF
  let hLp : MemLp a 2 torusResidualFrequencyMeasure := torusTimeH7Coord_memLp L hF
    (periodLiftTorusOperator_timeH5_integrable hL hK hM hI)
  let f₀ (z : ℝ × Coordinates 8) := η z.2 * periodLiftTorusKernelTime L K z
  let f := periodLiftTorusWeightedBridgeKernel L η K
  have hf : Measurable f := periodLiftTorusWeightedBridgeKernel_measurable η.continuous.measurable hK
  have hReindex : periodLiftSpectralInput a = periodLiftCellH7Coeff L (periodLiftTorusKernelTime L K) := by
    funext σ j
    obtain ⟨⟨k,l⟩,rfl⟩ := periodLiftOperatorGridEquiv.surjective j
    rw [periodLiftSpectralInput, Equiv.symm_apply_apply]
    exact (periodLiftCellH7Coeff_torusOperator hL hK hM hI σ k l).symm
  have hPhysical (ξ : WholeFrequency9) : periodLiftBridgeSpectralCoord L η a ξ =
      (wholeGaussianH7Weight ξ : ℂ) * bridgeTransferFourier f ξ := by
    let z := periodLiftAngularFrequency ξ
    let damp := periodLiftH7Damp z.1 z.2
    have hD (ξ : WholeFrequency9) :
        (periodLiftBridgeFactor ξ : ℂ) *
          periodLiftH7Damp (periodLiftAngularFrequency ξ).1 (periodLiftAngularFrequency ξ).2 =
          (wholeGaussianH7Weight ξ : ℂ) := by
      rw [← periodLiftH7Damp_complex_of_norm]
      unfold periodLiftBridgeFactor
      rw [← Complex.ofReal_mul, div_mul_cancel₀ _ (periodLiftH7Damp_norm_pos _ _).ne']
    have hLift := periodLiftAngularSpaceTimeFourier_periodic hL (periodLiftTorusKernelTime_measurable hK)
      (periodLiftTorusKernelTime_periodic K) (fun t u => hM t _) hI η z.1 z.2
    change (periodLiftBridgeFactor ξ : ℂ) * periodLiftH7Fourier L
      (periodLiftSpatialFourier η) (periodLiftSpectralInput a) z =
      (wholeGaussianH7Weight ξ : ℂ) * bridgeTransferFourier (f₀ ∘ periodLiftBridgeJoin) ξ
    rw [hReindex, ← hLift, ← mul_assoc, periodLiftWeightedAngular_eq_bridgeFourier]
    rw [show (periodLiftBridgeFactor ξ : ℂ) * damp = _ from hD ξ]
  change periodLiftBridgeOperator L hL η (hLp.toLp a) = bridgeH7Element f
  rw [periodLiftBridgeOperator_toLp hL η ha hLp]
  ext im : 1
  apply Lp.ext
  filter_upwards [periodLiftBridgeSpectralElement_coe hL η ha hLp im,bridgeH7Element_coe f hf im] with ξ h₁ h₂
  rw [h₁,h₂,periodLiftBridgeSpectralPart,hPhysical,bridgeWeightedFourierPart]
  cases im <;> simp [Complex.mul_re, Complex.mul_im]

end PAM4D
