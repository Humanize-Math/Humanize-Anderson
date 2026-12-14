import PAM4D.StochasticWard

/-!
# Constant Fourier mode of the physical mollified white noise

The spatial integral of the continuous version agrees almost surely
with the normalized constant white-noise evaluation times `L²`.
-/

open Filter MeasureTheory
open scoped BigOperators ENNReal InnerProductSpace

noncomputable section
namespace PAM4D

theorem expectation_integral_product {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure Z} [IsFiniteMeasure μ]
    (F G : Z → Ω → ℝ) (hF : Measurable (Function.uncurry F)) (hG : Measurable (Function.uncurry G))
    (B C : Ω → ℝ) (hB : MemLp B 2 P) (hC : MemLp C 2 P)
    (hFB : ∀ z ω, |F z ω| ≤ B ω) (hGC : ∀ z ω, |G z ω| ≤ C ω) :
    (∫ ω, (∫ x, F x ω ∂μ) * (∫ y, G y ω ∂μ) ∂P) =
      ∫ p : Z × Z, ∫ ω, F p.1 ω * G p.2 ω ∂P ∂(μ.prod μ) := by
  let H (q : (Z × Z) × Ω) : ℝ := F q.1.1 q.2 * G q.1.2 q.2
  have hM : Measurable H := (hF.comp ((measurable_fst.fst).prodMk measurable_snd)).mul
    (hG.comp ((measurable_fst.snd).prodMk measurable_snd))
  have hMajor : Integrable (fun q : (Z × Z) × Ω ↦ ‖B q.2‖ * ‖C q.2‖) ((μ.prod μ).prod P) := by
    apply (integrable_prod_iff ((hB.norm.aestronglyMeasurable.aemeasurable.mul hC.norm.aestronglyMeasurable.aemeasurable).comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_snd (μ := μ.prod μ) (ν := P))).aestronglyMeasurable).2
    refine ⟨.of_forall fun _ ↦ hB.norm.integrable_mul hC.norm, ?_⟩
    change Integrable (fun _ : Z × Z ↦ ∫ ω, ‖‖B ω‖ * ‖C ω‖‖ ∂P) (μ.prod μ)
    exact integrable_const _
  have hI : Integrable H ((μ.prod μ).prod P) := by
    refine hMajor.mono' hM.aestronglyMeasurable (.of_forall fun q ↦ ?_)
    simp only [H, norm_mul, Real.norm_eq_abs]
    exact mul_le_mul ((hFB _ _).trans (le_abs_self _)) ((hGC _ _).trans (le_abs_self _)) (abs_nonneg _) (abs_nonneg _)
  calc
    _ = ∫ ω, ∫ p : Z × Z, H (p, ω) ∂(μ.prod μ) ∂P := by
      apply integral_congr_ae
      exact .of_forall fun ω ↦ (integral_prod_mul (μ := μ) (ν := μ) (fun x ↦ F x ω) (fun y ↦ G y ω)).symm
    _ = _ := (integral_integral_swap hI).symm

variable {L : ℝ} [Fact (0 < L)]

theorem torusConstantNoiseTest_inner_self :
    ⟪torusConstantNoiseTest L, torusConstantNoiseTest L⟫_ℝ = 1 := by
  rw [MeasureTheory.L2.inner_def]
  have hi : (∫ x, ⟪torusConstantNoiseTest L x, torusConstantNoiseTest L x⟫_ℝ) =
      ∫ _ : PAMTorus L, (L⁻¹ ^ 2) ^ 2 := by
    apply integral_congr_ae
    filter_upwards [torusConstantNoiseTest_coe (L := L)] with x hx
    rw [hx, real_inner_self_eq_norm_sq, Real.norm_of_nonneg (sq_nonneg L⁻¹)]
  rw [hi, integral_const, Measure.real_def, torusVolume4, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  field_simp [(Fact.out : 0 < L).ne']
  ring

private theorem torusMollifier_covariance_integral {φ : PAMTorus L → ℝ} {M : ℝ}
    (hφ : Measurable φ) (hM : ∀ x, |φ x| ≤ M) (hMass : ∫ x, φ x = 1) :
    (∫ p : PAMTorus L × PAMTorus L, ∫ x, φ (p.1 - x) * φ (p.2 - x) ∂volume
      ∂((volume : Measure (PAMTorus L)).prod volume)) = L ^ 4 := by
  let ν : Measure (PAMTorus L) := volume
  let H (p : (PAMTorus L × PAMTorus L) × PAMTorus L) : ℝ := φ (p.1.1 - p.2) * φ (p.1.2 - p.2)
  have hH : Integrable H ((ν.prod ν).prod ν) := by
    refine (integrable_const (M ^ 2)).mono'
      (((hφ.comp (measurable_fst.fst.sub measurable_snd)).mul
        (hφ.comp (measurable_fst.snd.sub measurable_snd))).aestronglyMeasurable) (.of_forall fun p ↦ ?_)
    simp only [H, norm_mul, Real.norm_eq_abs, pow_two]
    exact mul_le_mul (hM _) (hM _) (abs_nonneg _) ((abs_nonneg _).trans (hM (p.1.1 - p.2)))
  rw [show (∫ p : PAMTorus L × PAMTorus L, ∫ x, φ (p.1 - x) * φ (p.2 - x) ∂ν ∂(ν.prod ν)) =
    ∫ x, ∫ p, H (p, x) ∂(ν.prod ν) ∂ν from integral_integral_swap hH]
  have hi (x : PAMTorus L) : (∫ y, φ (y - x) ∂ν) = 1 := by
    rw [integral_sub_right_eq_self, hMass]
  have ho (x : PAMTorus L) : (∫ p, H (p, x) ∂(ν.prod ν)) = 1 := by
    exact (integral_prod_mul (μ := ν) (ν := ν) (fun y ↦ φ (y - x)) (fun y ↦ φ (y - x))).trans
      (by rw [hi, one_mul])
  simp only [ho, integral_const, Measure.real_def]
  rw [show ν Set.univ = ENNReal.ofReal (L ^ 4) from torusVolume4 L,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul, mul_one]

/-- The spatial integral of the same regularized sample has precisely
the physical constant-noise factor used in the marked Ward identity. -/
theorem torusMollifiedNoise_integral_ae_eq_constantTest {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (W : WhiteNoiseLaw (volume : Measure (PAMTorus L)) P)
    {φ : PAMTorus L → ℝ} {M : ℝ} (hφ : Measurable φ) (hM : ∀ x, |φ x| ≤ M) (hMass : ∫ x, φ x = 1)
    (ξ : PAMTorus L → Ω → ℝ) (hξm : Measurable (Function.uncurry ξ))
    (hξ : ∀ x, ξ x =ᵐ[P] W.evaluate (mollifierNoiseTest hφ hM x))
    (B : Ω → ℝ) (hB : MemLp B 2 P) (hBound : ∀ x ω, |ξ x ω| ≤ B ω) :
    (fun ω ↦ ∫ x, ξ x ω) =ᵐ[P] fun ω ↦ L ^ 2 * W.evaluate (torusConstantNoiseTest L) ω := by
  let γ := W.evaluate (torusConstantNoiseTest L)
  let D (ω : Ω) : ℝ := ∫ x, ξ x ω
  have hγm : Measurable γ := W.measurable_evaluate _
  have hΓ : MemLp γ 2 P := (memLp_two_iff_integrable_sq hγm.aestronglyMeasurable).2 (by
    simpa [γ, sq_abs] using W.integrable_even_abs (torusConstantNoiseTest L) 1)
  have hL : 0 < L := Fact.out
  have hVolume : (volume : Measure (PAMTorus L)).real Set.univ = L ^ 4 := by
    rw [Measure.real_def, torusVolume4, ENNReal.toReal_ofReal (by positivity)]
  have hDm : Measurable D := hξm.stronglyMeasurable.integral_prod_left'.measurable
  have hD (ω : Ω) : |D ω| ≤ L ^ 4 * |B ω| := by
    have h := norm_integral_le_of_norm_le_const (μ := (volume : Measure (PAMTorus L)))
      (f := fun x ↦ ξ x ω) (C := |B ω|)
      (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact (hBound x ω).trans (le_abs_self _))
    simpa [D, hVolume, Real.norm_eq_abs, mul_comm] using h
  have hDL : MemLp D 2 P := (memLp_two_iff_integrable_sq hDm.aestronglyMeasurable).2 (by
    refine (((memLp_two_iff_integrable_sq hB.aestronglyMeasurable).1 hB).const_mul ((L ^ 4) ^ 2)).mono'
      (hDm.pow_const 2).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (D ω), ← sq_abs (B ω), ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hD _) 2)
  have hpair (x y : PAMTorus L) : (∫ ω, ξ x ω * ξ y ω ∂P) =
      ∫ z, φ (x - z) * φ (y - z) := by
    rw [integral_congr_ae ((hξ x).mul (hξ y))]
    exact (W.integral_product_pair _ _).trans (mollifierNoiseTest_inner hφ hM x y)
  have hDD : (∫ ω, D ω ^ 2 ∂P) = L ^ 4 := by
    simp only [pow_two, D]
    rw [expectation_integral_product ξ ξ hξm hξm B B hB hB hBound hBound]
    exact (integral_congr_ae (.of_forall fun p : PAMTorus L × PAMTorus L ↦ hpair p.1 p.2)).trans
      (torusMollifier_covariance_integral hφ hM hMass)
  have hΓΓ : (∫ ω, γ ω ^ 2 ∂P) = 1 := by
    simp only [pow_two, γ]
    exact (W.integral_product_pair _ _).trans torusConstantNoiseTest_inner_self
  have hCross (y : PAMTorus L) : (∫ ω, γ ω * ξ y ω ∂P) = L⁻¹ ^ 2 := by
    have he := integral_congr_ae ((Filter.EventuallyEq.refl (ae P) γ).mul (hξ y))
    exact he.trans ((W.integral_product_pair _ _).trans (by rw [torusConstantNoiseTest_inner_mollifier, hMass, mul_one]))
  have hDG : (∫ ω, γ ω * D ω ∂P) = L ^ 2 := by
    let F (_ : PAMTorus L) := γ
    have hs := expectation_integral_product (μ := (volume : Measure (PAMTorus L))) F ξ (hγm.comp measurable_snd) hξm
      (fun ω ↦ ‖γ ω‖) B hΓ.norm hB (fun _ ω ↦ (Real.norm_eq_abs (γ ω)).ge) hBound
    have hi (ω : Ω) : (∫ x, F x ω) = L ^ 4 * γ ω := by rw [integral_const, hVolume, smul_eq_mul]
    change (∫ ω, (∫ x, F x ω) * D ω ∂P) =
      ∫ p : PAMTorus L × PAMTorus L, ∫ ω, γ ω * ξ p.2 ω ∂P ∂(volume.prod volume) at hs
    simp_rw [hi, mul_assoc, integral_const_mul, hCross] at hs
    let ν : Measure (PAMTorus L) := volume
    have hp : (ν.prod ν).real Set.univ = L ^ 8 := by
      rw [Measure.real_def, ← Set.univ_prod_univ, Measure.prod_prod]
      change ((volume : Measure (PAMTorus L)) Set.univ * (volume : Measure (PAMTorus L)) Set.univ).toReal = _
      rw [torusVolume4]
      rw [← ENNReal.ofReal_mul (by positivity), ENNReal.toReal_ofReal (by positivity), ← pow_add]
    change (L ^ 4 * ∫ ω, γ ω * D ω ∂P) = ∫ _ : PAMTorus L × PAMTorus L, L⁻¹ ^ 2 ∂(ν.prod ν) at hs
    rw [integral_const, hp, smul_eq_mul] at hs
    apply mul_left_cancel₀ (pow_ne_zero _ hL.ne')
    exact hs.trans (by field_simp [hL.ne']; ring)
  have hDiff : Integrable (fun ω ↦ (D ω - L ^ 2 * γ ω) ^ 2) P :=
    (memLp_two_iff_integrable_sq (hDm.sub (measurable_const.mul hγm)).aestronglyMeasurable).1
      (hDL.sub (hΓ.const_mul _))
  have hZero : (∫ ω, (D ω - L ^ 2 * γ ω) ^ 2 ∂P) = 0 := by
    have hEq (ω : Ω) : (D ω - L ^ 2 * γ ω) ^ 2 =
        (D ω ^ 2 - (2 * L ^ 2) * (γ ω * D ω)) + L ^ 4 * γ ω ^ 2 := by ring
    have hI₁ := (memLp_two_iff_integrable_sq hDm.aestronglyMeasurable).1 hDL
    have hI₂ : Integrable (fun ω ↦ (2 * L ^ 2) * (γ ω * D ω)) P := (hΓ.integrable_mul hDL).const_mul _
    have hI₃ := ((memLp_two_iff_integrable_sq hγm.aestronglyMeasurable).1 hΓ).const_mul (L ^ 4)
    simp_rw [hEq]
    have hAdd := integral_add (hI₁.sub hI₂) hI₃
    change (∫ ω, D ω ^ 2 - (2 * L ^ 2) * (γ ω * D ω) + L ^ 4 * γ ω ^ 2 ∂P) = _ at hAdd
    have hSub := integral_sub hI₁ hI₂
    change (∫ ω, D ω ^ 2 - (2 * L ^ 2) * (γ ω * D ω) ∂P) = _ at hSub
    rw [hAdd]
    change (∫ ω, D ω ^ 2 - (2 * L ^ 2) * (γ ω * D ω) ∂P) + (∫ ω, L ^ 4 * γ ω ^ 2 ∂P) = 0
    rw [hSub, integral_const_mul, integral_const_mul, hDD, hDG, hΓΓ]
    ring
  have hz := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hDiff).mp hZero
  filter_upwards [hz] with ω hω
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hω)

end PAM4D
