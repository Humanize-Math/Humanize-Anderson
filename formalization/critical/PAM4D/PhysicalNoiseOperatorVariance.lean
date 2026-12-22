import PAM4D.PhysicalNoiseVariance

/-! The L⁻⁴ mode bound for multiplication by the actual physical noise. -/

open Filter Function MeasureTheory
open scoped BigOperators ENNReal InnerProductSpace

noncomputable section

namespace PAM4D

variable {L : ℝ} [Fact (0 < L)]
local notation "T" => PAMTorus L

private theorem operatorModeFn_measurable (k : Grid 4) : Measurable (torusOperatorModeFn L k) :=
  measurable_const.mul (Finset.measurable_prod _ fun j _ ↦
    (fourier (k j)).continuous.measurable.comp (measurable_pi_apply j))

private theorem operatorModeFn_norm (k : Grid 4) (x : T) : ‖torusOperatorModeFn L k x‖ = L⁻¹ ^ (2 : ℕ) := by
  have hnorm (j : Fin 4) : ‖fourier (k j) (x j)‖ = 1 := Circle.norm_coe _
  simp only [torusOperatorModeFn,norm_mul,norm_prod,hnorm,Finset.prod_const_one,mul_one,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg L⁻¹)]

private theorem torusMultiplication_mode_integral (A : C(T,ℂ)) (k l : Grid 4) :
    torusOperatorKernelCoeff (torusMultiplication A) k l =
      ∫ x, (star (torusOperatorModeFn L k x) * torusOperatorModeFn L l x) * A x := by
  rw [torusOperatorKernelCoeff,MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [torusOperatorMode_coe (L := L) k,torusOperatorMode_coe (L := L) l,
    torusMultiplication_coe A (torusOperatorMode L l)] with x hk hl hA
  rw [RCLike.inner_apply',hA,hk,hl,starRingEnd_apply]
  ring

set_option maxHeartbeats 650000 in
/-- The first white-noise insertion has the required diagonal scale in
the actual orthonormal operator matrix. The bound holds with an arbitrary
bounded real mollifier and its physical Haar L¹ mass. -/
theorem torusMollifiedNoiseMultiplication_mode_secondMoment_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (W : WhiteNoiseLaw (volume : Measure T) P) {φ : T → ℝ} {M : ℝ}
    (hφ : Measurable φ) (hφB : ∀ x, |φ x| ≤ M)
    (ξ : T → Ω → ℝ) (hξ : Measurable (uncurry ξ))
    (hV : ∀ x, ξ x =ᵐ[P] W.evaluate (mollifierNoiseTest hφ hφB x))
    {B : Ω → ℝ} (hB : MemLp B 2 P) (hξB : ∀ x ω, |ξ x ω| ≤ B ω)
    (A : Ω → C(T,ℂ)) (hA : ∀ ω x, A ω x = (ξ x ω : ℂ))
    (k l : Grid 4) :
    (∫ ω, ‖torusOperatorKernelCoeff (torusMultiplication (A ω)) k l‖ ^ 2 ∂P) ≤
      2 * (∫ x, |φ x|) ^ 2 * L⁻¹ ^ (4 : ℕ) := by
  let w (x : T) := star (torusOperatorModeFn L k x) * torusOperatorModeFn L l x
  have hw : Measurable w :=
    (Complex.continuous_conj.measurable.comp (operatorModeFn_measurable k)).mul (operatorModeFn_measurable l)
  have hwN (x : T) : ‖w x‖ = L⁻¹ ^ (4 : ℕ) := by
    unfold w
    rw [norm_mul,norm_star,operatorModeFn_norm,operatorModeFn_norm,← pow_add]
  let u (ω : Ω) := ∫ x, (w x).re * ξ x ω
  let v (ω : Ω) := ∫ x, (w x).im * ξ x ω
  have hI (ω : Ω) : Integrable (fun x ↦ w x * A ω x) := by
    refine (integrable_const (L⁻¹ ^ (4 : ℕ) * ‖A ω‖)).mono'
      (hw.mul (A ω).continuous.measurable).aestronglyMeasurable (.of_forall fun x ↦ ?_)
    change ‖w x * A ω x‖ ≤ L⁻¹ ^ (4 : ℕ) * ‖A ω‖
    rw [norm_mul,hwN]
    exact mul_le_mul_of_nonneg_left ((A ω).norm_coe_le_norm x) (by positivity)
  have hu (ω : Ω) : (torusOperatorKernelCoeff (torusMultiplication (A ω)) k l).re = u ω := by
    rw [torusMultiplication_mode_integral]
    change Complex.reCLM (∫ x, w x * A ω x) = _
    rw [← Complex.reCLM.integral_comp_comm (hI ω)]
    exact integral_congr_ae (.of_forall fun x ↦ by
      show (w x * A ω x).re = _
      rw [hA,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero])
  have hv (ω : Ω) : (torusOperatorKernelCoeff (torusMultiplication (A ω)) k l).im = v ω := by
    rw [torusMultiplication_mode_integral]
    change Complex.imCLM (∫ x, w x * A ω x) = _
    rw [← Complex.imCLM.integral_comp_comm (hI ω)]
    exact integral_congr_ae (.of_forall fun x ↦ by
      show (w x * A ω x).im = _
      rw [hA,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add])
  have hU : (∫ ω, u ω ^ 2 ∂P) ≤ (∫ x, |φ x|) ^ 2 * L⁻¹ ^ (4 : ℕ) :=
    torusMollifiedNoise_linearMode_secondMoment_le W hφ hφB ξ hξ hV hB hξB
      (fun x ↦ (w x).re) (Complex.continuous_re.measurable.comp hw)
      (fun x ↦ (Complex.abs_re_le_norm _).trans (hwN x).le)
  have hV' : (∫ ω, v ω ^ 2 ∂P) ≤ (∫ x, |φ x|) ^ 2 * L⁻¹ ^ (4 : ℕ) :=
    torusMollifiedNoise_linearMode_secondMoment_le W hφ hφB ξ hξ hV hB hξB
      (fun x ↦ (w x).im) (Complex.continuous_im.measurable.comp hw)
      (fun x ↦ (Complex.abs_im_le_norm _).trans (hwN x).le)
  have hInt (c : T → ℝ) (hc : Measurable c) (hcb : ∀ x, |c x| ≤ L⁻¹ ^ (4 : ℕ)) :
      Integrable (fun ω ↦ (∫ x, c x * ξ x ω) ^ 2) P := by
    have hF : Measurable (fun z : T × Ω ↦ c z.1 * ξ z.1 z.2) := (hc.comp measurable_fst).mul hξ
    have hM : Measurable (fun ω ↦ ∫ x, c x * ξ x ω) := hF.stronglyMeasurable.integral_prod_left'.measurable
    have hLp : MemLp (fun ω ↦ ∫ x, c x * ξ x ω) 2 P := by
      refine (hB.const_mul ((L^4) * L⁻¹ ^ (4 : ℕ))).mono' hM.aestronglyMeasurable (.of_forall fun ω ↦ ?_)
      have hB₀ : 0 ≤ B ω := (abs_nonneg _).trans (hξB 0 ω)
      refine (norm_integral_le_integral_norm _).trans ?_
      refine (integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
        (integrable_const (L⁻¹ ^ (4 : ℕ) * B ω)) (.of_forall fun x ↦ ?_)).trans_eq ?_
      · change ‖c x * ξ x ω‖ ≤ _
        rw [Real.norm_eq_abs,abs_mul]
        exact mul_le_mul (hcb x) (hξB x ω) (abs_nonneg _) (by positivity)
      · rw [integral_const, Measure.real_def, torusVolume4, ENNReal.toReal_ofReal (by positivity),
          smul_eq_mul, mul_assoc]
    exact hLp.integrable_sq
  have huI := hInt (fun x ↦ (w x).re) (Complex.continuous_re.measurable.comp hw)
    (fun x ↦ (Complex.abs_re_le_norm _).trans (hwN x).le)
  have hvI := hInt (fun x ↦ (w x).im) (Complex.continuous_im.measurable.comp hw)
    (fun x ↦ (Complex.abs_im_le_norm _).trans (hwN x).le)
  have hNorm (ω : Ω) : ‖torusOperatorKernelCoeff (torusMultiplication (A ω)) k l‖ ^ 2 =
      u ω ^ 2 + v ω ^ 2 := by rw [Complex.sq_norm,Complex.normSq_apply,hu,hv,pow_two,pow_two]
  simp_rw [hNorm]
  rw [integral_add huI hvI]
  exact (add_le_add hU hV').trans_eq (by ring)

end PAM4D
