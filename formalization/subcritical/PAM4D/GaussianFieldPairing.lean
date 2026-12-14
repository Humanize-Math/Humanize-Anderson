import PAM4D.WholeGaussianSobolev
import PAM4D.ParametrixResidualExpectation
import PAM4D.NoiseLinear
import PAM4D.FrequencyTightness

/-!
# White-noise pairings of the actual weighted Fourier realization
-/

open Filter Function MeasureTheory
open scoped ENNReal InnerProductSpace

noncomputable section
namespace PAM4D

variable {Ω X D : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace D]
variable {P : Measure Ω} {ρ : Measure X} {ν : Measure D} [SFinite P] [SFinite ν]

private theorem gaussianPairing_real_inner (x y : ℝ) : ⟪x, y⟫_ℝ = x * y := by
  simp [RCLike.inner_apply', mul_comm]

/-- Every Hilbert-space pairing of a joint white-noise field is the
same white-noise evaluation of the integrated deterministic response. -/
theorem WhiteNoiseLaw.weightedL2_pairing (W : WhiteNoiseLaw ρ P)
    (F : D → Lp ℝ 2 ρ) (Z : D × Ω → ℝ) (hZ : Measurable Z)
    (hZe : ∀ d, (fun ω ↦ Z (d,ω)) =ᵐ[P] W.evaluate (F d))
    (w : D → ℝ) (hw : Measurable w) (G : Ω → Lp ℝ 2 ν)
    (hG : ∀ᵐ ω ∂P, ⇑(G ω) =ᵐ[ν] fun d ↦ w d * Z (d,ω))
    (a : Lp ℝ 2 ν)
    (hI : Integrable (fun d ↦ (a d * w d) • F d) ν)
    (hPair : MemLp (fun ω ↦ ⟪a, G ω⟫_ℝ) 2 P) :
    (fun ω ↦ ⟪a, G ω⟫_ℝ) =ᵐ[P] W.evaluate (∫ d, (a d * w d) • F d ∂ν) := by
  let ψ := ∫ d, (a d * w d) • F d ∂ν
  let Y := hPair.toLp (fun ω ↦ ⟪a, G ω⟫_ℝ)
  let S := W.linearIsometry.toContinuousLinearMap
  have hYeq : Y = S ψ := by
    apply ext_inner_left ℝ
    intro p
    let b (d : D) : ℝ := a d * w d
    let R (ω : Ω) (d : D) : ℝ := p ω * (b d * Z (d,ω))
    have hb : AEStronglyMeasurable b ν := (Lp.aestronglyMeasurable a).mul hw.aestronglyMeasurable
    have hZprod : AEStronglyMeasurable (uncurry fun ω d ↦ Z (d,ω)) (P.prod ν) :=
      (hZ.comp measurable_swap).aestronglyMeasurable
    have hR : AEStronglyMeasurable (uncurry R) (P.prod ν) :=
      (Lp.aestronglyMeasurable p).fst.mul (hb.snd.mul hZprod)
    have hS (d : D) : (fun ω ↦ b d * Z (d,ω)) =ᵐ[P] ⇑(S (b d • F d)) := by
      have h := W.linearIsometry_coeFn (F d)
      filter_upwards [hZe d, h, Lp.coeFn_smul (b d) (W.linearIsometry (F d))] with ω h₁ h₂ h₃
      change b d * Z (d,ω) = W.linearIsometry (b d • F d) ω
      rw [map_smul, h₃, Pi.smul_apply, smul_eq_mul, h₂, h₁]
    have hSections (d : D) : Integrable (fun ω ↦ R ω d) P :=
      ((Lp.memLp p).integrable_mul (Lp.memLp (S (b d • F d)))).congr
        ((hS d).symm.mono fun ω h ↦ congrArg (p ω * ·) h)
    have hBound (d : D) : (∫ ω, ‖R ω d‖ ∂P) ≤ ‖p‖ * ‖b d • F d‖ := by
      rw [integral_congr_ae ((hS d).mono fun ω h ↦ congrArg (fun x ↦ ‖p ω * x‖) h)]
      have h := integral_norm_product_le_residualL2 (Lp.memLp p) (Lp.memLp (S (b d • F d)))
      have hNorm (u : Lp ℝ 2 P) : residualCoefficientL2 P u = ‖u‖ := by
        rw [Lp.norm_def, residualCoefficientL2_eLpNorm (Lp.memLp u)]
        exact (ENNReal.toReal_ofReal (Real.sqrt_nonneg _)).symm
      rw [hNorm, hNorm] at h
      exact h.trans_eq (congrArg (‖p‖ * ·) (W.linearIsometry.norm_map (b d • F d)))
    have hRI : Integrable (uncurry R) (P.prod ν) := by
      refine (integrable_prod_iff' hR).mpr ⟨.of_forall hSections, ?_⟩
      refine (hI.norm.const_mul ‖p‖).mono' hR.prod_swap.norm.integral_prod_right' ?_
      exact .of_forall fun d ↦ by
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
        exact hBound d
    have hL : ⟪p, Y⟫_ℝ = ∫ ω, ∫ d, R ω d ∂ν ∂P := by
      rw [MeasureTheory.L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hPair.coeFn_toLp, hG] with ω hY hω
      rw [show Y ω = ⟪a, G ω⟫_ℝ from hY, MeasureTheory.L2.inner_def]
      simp only [gaussianPairing_real_inner]
      change p ω * (∫ d, a d * G ω d ∂ν) = _
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact hω.mono fun d hd ↦ by
        change p ω * (a d * G ω d) = p ω * (b d * Z (d,ω))
        rw [hd, show a d * (w d * Z (d,ω)) = b d * Z (d,ω) by simp only [b, mul_assoc]]
    rw [hL, integral_integral_swap hRI]
    let L : Lp ℝ 2 ρ →L[ℝ] ℝ := (innerSL ℝ p).comp S
    change (∫ d, ∫ ω, R ω d ∂P ∂ν) = L (∫ d, b d • F d ∂ν)
    rw [← L.integral_comp_comm hI]
    apply integral_congr_ae
    exact .of_forall fun d ↦ by
      change (∫ ω, R ω d ∂P) = ⟪p, S (b d • F d)⟫_ℝ
      rw [MeasureTheory.L2.inner_def]
      simp only [gaussianPairing_real_inner]
      exact integral_congr_ae ((hS d).mono fun ω h ↦ congrArg (p ω * ·) h)
  have hYrep : ⇑Y =ᵐ[P] fun ω ↦ ⟪a, G ω⟫_ℝ := hPair.coeFn_toLp
  have hRep : ⇑(S ψ) =ᵐ[P] W.evaluate ψ := W.linearIsometry_coeFn ψ
  rw [← hYeq] at hRep
  exact hYrep.symm.trans hRep

omit [SFinite P] in
theorem WhiteNoiseLaw.jointEvaluation_lintegral_sq (W : WhiteNoiseLaw ρ P)
    (f : Lp ℝ 2 ρ) (Z : Ω → ℝ) (hZ : Z =ᵐ[P] W.evaluate f) :
    (∫⁻ ω, ENNReal.ofReal (Z ω ^ 2) ∂P) = ENNReal.ofReal (‖f‖ ^ 2) := by
  have h := (W.linearIsometry_coeFn f).trans hZ.symm
  rw [← W.linearIsometry.norm_map f, lp_two_lintegral]
  refine (lintegral_congr_ae (h.mono fun ω hω ↦ ?_)).symm
  change ENNReal.ofReal (‖W.linearIsometry f ω‖ ^ 2) = ENNReal.ofReal (Z ω ^ 2)
  rw [hω, Real.norm_eq_abs, sq_abs]

/-- Every test of the square-integrable weighted field obtained from a
uniformly bounded family is a single white-noise evaluation. Both
square integrability and Bochner integrability follow from the weights. -/
theorem WhiteNoiseLaw.weightedL2_pairing_of_bounded (W : WhiteNoiseLaw ρ P)
    (F : D → Lp ℝ 2 ρ) (hF : StronglyMeasurable F) {A : ℝ} (hAF : ∀ d, ‖F d‖ ≤ A)
    (Z : D × Ω → ℝ) (hZ : Measurable Z)
    (hZe : ∀ d, (fun ω ↦ Z (d,ω)) =ᵐ[P] W.evaluate (F d))
    (w : D → ℝ) (hw : Measurable w) (hwi : MemLp w 2 ν)
    (G : Ω → Lp ℝ 2 ν) (hGmeas : StronglyMeasurable G)
    (hG : ∀ᵐ ω ∂P, ⇑(G ω) =ᵐ[ν] fun d ↦ w d * Z (d,ω))
    (a : Lp ℝ 2 ν) :
    (fun ω ↦ ⟪a, G ω⟫_ℝ) =ᵐ[P] W.evaluate (∫ d, (a d * w d) • F d ∂ν) := by
  have hWI : Integrable (fun d ↦ w d ^ 2) ν := (memLp_two_iff_integrable_sq hw.aestronglyMeasurable).mp hwi
  let Z₀ (z : Ω × D) : ℝ := w z.2 * Z (z.2,z.1)
  have hZ₀ : Measurable Z₀ := (hw.comp measurable_snd).mul (hZ.comp measurable_swap)
  have hGSq : MemLp G 2 P := by
    apply (memLp_two_iff_integrable_sq_norm hGmeas.aestronglyMeasurable).mpr
    refine ⟨(hGmeas.norm.pow 2).aestronglyMeasurable, ?_⟩
    simp only [HasFiniteIntegral, Real.enorm_of_nonneg (sq_nonneg _)]
    have hG₀ : (fun ω ↦ ENNReal.ofReal (‖G ω‖ ^ 2)) =ᵐ[P]
        fun ω ↦ ∫⁻ d, ENNReal.ofReal (Z₀ (ω,d) ^ 2) ∂ν := by
      filter_upwards [hG] with ω hω
      rw [lp_two_lintegral]
      apply lintegral_congr_ae
      exact hω.mono fun d hd ↦ by
        change ENNReal.ofReal (‖G ω d‖ ^ 2) = ENNReal.ofReal (Z₀ (ω,d) ^ 2)
        rw [hd, Real.norm_eq_abs, sq_abs]
    rw [lintegral_congr_ae hG₀, lintegral_lintegral_swap (hZ₀.pow_const 2).ennreal_ofReal.aemeasurable]
    have hB (d : D) : (∫⁻ ω, ENNReal.ofReal (Z₀ (ω,d) ^ 2) ∂P) ≤
        ENNReal.ofReal (A ^ 2) * ENNReal.ofReal (w d ^ 2) := by
      have hNorm (ω : Ω) : Z₀ (ω,d) ^ 2 = w d ^ 2 * Z (d,ω) ^ 2 := mul_pow _ _ _
      simp_rw [hNorm, ENNReal.ofReal_mul (sq_nonneg (w d))]
      have hz : Measurable (fun ω ↦ ENNReal.ofReal (Z (d,ω) ^ 2)) :=
        ((hZ.comp (measurable_const.prodMk measurable_id)).pow_const 2).ennreal_ofReal
      rw [lintegral_const_mul _ hz, W.jointEvaluation_lintegral_sq (F d) _ (hZe d), mul_comm]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hAF d) _)) le_rfl
    refine (lintegral_mono hB).trans_lt ?_
    rw [lintegral_const_mul _ (hw.pow_const 2).ennreal_ofReal,
      ← ofReal_integral_eq_lintegral_ofReal hWI (.of_forall fun _ ↦ sq_nonneg _)]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hPair : MemLp (fun ω ↦ ⟪a, G ω⟫_ℝ) 2 P := (innerSL ℝ a).comp_memLp' hGSq
  have hI : Integrable (fun d ↦ (a d * w d) • F d) ν := by
    have hf : AEStronglyMeasurable (fun d ↦ (a d * w d) • F d) ν :=
      ((Lp.aestronglyMeasurable a).mul hw.aestronglyMeasurable).smul hF.aestronglyMeasurable
    refine (((Lp.memLp a).integrable_mul hwi).norm.mul_const A).mono' hf ?_
    exact .of_forall fun d ↦ by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hAF d) (norm_nonneg _)
  exact W.weightedL2_pairing F Z hZ hZe w hw G hG a hI hPair

end PAM4D
