import PAM4D.AngularKernelLocalization
import PAM4D.BoundedKernelFamily

/-! Weighted Fourier H⁻⁷ elements of integrable physical H⁻⁵ time
families, with a jointly measurable realization. -/

open Filter Function MeasureTheory Set VectorFourier
open scoped BigOperators ENNReal FourierTransform

noncomputable section

namespace PAM4D

def torusTimeH7Coord (L : ℝ) (F : ℝ → TorusOperatorH5) (z : TorusResidualFrequency) : ℂ :=
  (Real.sqrt (torusResidualH7toH5Weight L z) : ℂ) * angularKernelFourier F z.1 z.2

private theorem torusH7Multiplier_measurable (L : ℝ) :
    Measurable (fun z : TorusResidualFrequency => (Real.sqrt (torusResidualH7toH5Weight L z) : ℂ)) := by
  apply measurable_from_prod_countable
  intro kl
  unfold torusResidualH7toH5Weight
  fun_prop

private theorem torusOperatorH5_evaluation_continuous (kl : Grid 4 × Grid 4) :
    Continuous (fun X : TorusOperatorH5 => X kl) := by
  have hl : LipschitzWith 1 (fun X : TorusOperatorH5 => X kl) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    simpa only [dist_eq_norm, NNReal.coe_one, one_mul, lp.coeFn_sub, Pi.sub_apply] using
      lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (x-y) kl
  exact hl.continuous

set_option maxHeartbeats 600000 in
theorem torusTimeH7Coord_family_measurable {Ω : Type*} [MeasurableSpace Ω] (L : ℝ)
    {F : Ω × ℝ → TorusOperatorH5} (hF : StronglyMeasurable F) :
    Measurable (fun z : Ω × TorusResidualFrequency =>
      torusTimeH7Coord L (fun t => F (z.1,t)) z.2) := by
  let G (z : (Ω × ℝ) × ℝ) :=
    Complex.exp ((-(z.1.2*z.2) : ℝ) * Complex.I) • F (z.1.1,z.2)
  have hP : Continuous (fun z : ℝ × ℝ => Complex.exp ((-(z.1*z.2) : ℝ) * Complex.I)) := by fun_prop
  have hG : StronglyMeasurable G :=
    (hP.stronglyMeasurable.comp_measurable
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).smul
      (hF.comp_measurable ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  let Fhat (z : Ω × ℝ) : TorusOperatorH5 := ∫ t : ℝ, G (z,t)
  have hhat : StronglyMeasurable Fhat := hG.integral_prod_right'
  have hhat_apply (z : Ω × ℝ) : Fhat z = angularKernelFourier (fun t => F (z.1,t)) z.2 := rfl
  letI : MeasurableSpace TorusOperatorH5 := borel _
  letI : BorelSpace TorusOperatorH5 := ⟨rfl⟩
  have hEval : Measurable (fun z : TorusOperatorH5 × (Grid 4 × Grid 4) => z.1 z.2) := by
    apply measurable_from_prod_countable
    intro kl
    exact (torusOperatorH5_evaluation_continuous kl).measurable
  have hproj : Measurable (fun z : Ω × TorusResidualFrequency => (z.1,z.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hmode : Measurable (fun z : Ω × TorusResidualFrequency => z.2.2) :=
    measurable_snd.comp measurable_snd
  have he : Measurable (fun z : Ω × TorusResidualFrequency => Fhat (z.1,z.2.1) z.2.2) :=
    hEval.comp ((hhat.measurable.comp hproj).prodMk hmode)
  simpa only [torusTimeH7Coord, hhat_apply] using
    ((torusH7Multiplier_measurable L).comp (measurable_snd (α := Ω))).mul he

theorem torusTimeH7Coord_lintegral_spatial (L σ : ℝ) (F : ℝ → TorusOperatorH5) :
    (∫⁻ kl : Grid 4 × Grid 4, ENNReal.ofReal (‖torusTimeH7Coord L F (σ,kl)‖ ^ 2) ∂Measure.count) ≤
      ENNReal.ofReal (angularTimeInvBracket σ ^ 4 * ‖angularKernelFourier F σ‖ ^ 2) := by
  let u := angularKernelFourier F σ
  have hr : 0 ≤ angularTimeInvBracket σ ^ 4 := pow_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) _
  rw [lintegral_count, ENNReal.ofReal_mul hr]
  calc
    _ ≤ ∑' kl : Grid 4 × Grid 4, ENNReal.ofReal (angularTimeInvBracket σ ^ 4) *
        ENNReal.ofReal (‖u kl‖ ^ 2) := by
      apply ENNReal.tsum_le_tsum
      intro kl
      rw [torusTimeH7Coord, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt (torusResidualH7toH5Weight_nonneg _ _), ← ENNReal.ofReal_mul hr]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (torusResidualH7toH5Weight_le L (σ, kl)) (sq_nonneg _))
    _ = _ := by
      have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
      have hs : Summable (fun kl => ‖u kl‖ ^ 2) := by
        simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using (memℓp_gen_iff hp).mp (lp.memℓp u)
      have hn : ‖u‖ ^ 2 = ∑' kl, ‖u kl‖ ^ 2 := by
        simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using lp.norm_rpow_eq_tsum hp u
      rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hs, ← hn]

theorem torusTimeH7Coord_measurable (L : ℝ) {F : ℝ → TorusOperatorH5}
    (hF : StronglyMeasurable F) : Measurable (torusTimeH7Coord L F) := by
  have hSm := angularKernelFourier_stronglyMeasurable hF
  apply measurable_from_prod_countable
  intro kl
  exact ((torusH7Multiplier_measurable L).comp (measurable_id.prodMk measurable_const)).mul
    ((torusOperatorH5_evaluation_continuous kl).comp_stronglyMeasurable hSm).measurable

theorem torusTimeH7Coord_memLp (L : ℝ) {F : ℝ → TorusOperatorH5}
    (hF : StronglyMeasurable F) (_hI : Integrable F) : MemLp (torusTimeH7Coord L F) 2 torusResidualFrequencyMeasure := by
  have hm := torusTimeH7Coord_measurable L hF
  apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
  refine ⟨(hm.norm.pow_const 2).aestronglyMeasurable, ?_⟩
  simp only [HasFiniteIntegral, Real.enorm_of_nonneg (sq_nonneg _), torusResidualFrequencyMeasure]
  rw [lintegral_prod _ (hm.norm.pow_const 2).ennreal_ofReal.aemeasurable]
  let C := ∫ t, ‖F t‖
  have hC : ∀ σ, ‖angularKernelFourier F σ‖ ≤ C := by
    intro σ
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    apply integral_congr_ae
    exact .of_forall fun t => by
      change ‖Complex.exp ((-(σ*t) : ℝ) * Complex.I) • F t‖ = ‖F t‖
      rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hWt (σ : ℝ) : angularTimeInvBracket σ ^ 4 ≤ (1 + σ ^ 2)⁻¹ := by
    have hSq : angularTimeInvBracket σ ^ 2 = (1 + σ ^ 2)⁻¹ := by
      rw [angularTimeInvBracket, angularTimeBracket, inv_pow, Real.sq_sqrt (by positivity)]
    rw [show (4 : ℕ) = 2*2 by decide, pow_mul, hSq]
    rw [pow_two]
    have h₀ : 0 ≤ (1 + σ ^ 2 : ℝ)⁻¹ := by positivity
    have h₁ : (1 + σ ^ 2 : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [sq_nonneg σ])
    simpa only [one_mul] using mul_le_mul_of_nonneg_right h₁ h₀
  have hDomI : Integrable (fun σ : ℝ => C^2 * (1 + σ^2)⁻¹) :=
    integrable_inv_one_add_sq.const_mul _
  have hDom : (∫⁻ σ, ENNReal.ofReal (C^2 * (1 + σ^2)⁻¹)) < ∞ := by
    have hNonneg (σ : ℝ) : 0 ≤ C^2 * (1 + σ^2)⁻¹ := by positivity
    have h := hDomI.hasFiniteIntegral
    unfold HasFiniteIntegral at h
    convert h using 1
    exact lintegral_congr fun σ => (Real.enorm_of_nonneg (hNonneg σ)).symm
  refine (lintegral_mono fun σ => (torusTimeH7Coord_lintegral_spatial L σ F).trans ?_).trans_lt hDom
  rw [mul_comm (C^2)]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul (hWt σ)
    (pow_le_pow_left₀ (norm_nonneg _) (hC σ) _) (sq_nonneg _) (inv_nonneg.mpr (by positivity)))

/-- Every jointly measurable and samplewise integrable H⁻⁵ time
kernel determines a measurable actual isotropic H⁻⁷ element. -/
theorem torusTimeH7Element_family_measurable {Ω : Type*} [MeasurableSpace Ω] (L : ℝ)
    {F : Ω × ℝ → TorusOperatorH5} (hF : StronglyMeasurable F)
    (hI : ∀ ω, Integrable (fun t => F (ω,t))) :
    let m (ω : Ω) : MemLp (torusTimeH7Coord L (fun t => F (ω,t))) 2 torusResidualFrequencyMeasure :=
      torusTimeH7Coord_memLp L (hF.comp_measurable (measurable_const.prodMk measurable_id)) (hI ω)
    @Measurable Ω (Lp ℂ 2 torusResidualFrequencyMeasure) _ (borel _)
      (fun ω => (m ω).toLp (torusTimeH7Coord L (fun t => F (ω,t)))) := by
  intro m
  letI : MeasurableSpace (Lp ℂ 2 torusResidualFrequencyMeasure) := borel _
  letI : BorelSpace (Lp ℂ 2 torusResidualFrequencyMeasure) := ⟨rfl⟩
  letI : SFinite torusResidualFrequencyMeasure := by unfold torusResidualFrequencyMeasure; infer_instance
  letI : MeasureTheory.IsSeparable torusResidualFrequencyMeasure := inferInstance
  exact complexKernelLp_measurable (torusTimeH7Coord_family_measurable L hF) m

end PAM4D
