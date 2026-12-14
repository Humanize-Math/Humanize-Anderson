import FixedMass.PhysicalRoughWeight

/-! Weighted composition through a translation-invariant connector. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 850000 in
theorem weighted_integral_twoKernelFactors_le {R M : ℝ} (hR : 0 < R) (hM : 0 ≤ M)
    (F K G : UnitTorus → ℂ) (hF : Measurable F) (hK : Measurable K) (hG : Measurable G)
    {DF DK DG : ℝ} (hDF : 0 ≤ DF) (hDK : 0 ≤ DK) (hDG : 0 ≤ DG)
    (hFb : ∀ u, ‖F u‖ ≤ DF) (hKb : ∀ u, ‖K u‖ ≤ DK) (hGb : ∀ u, ‖G u‖ ≤ DG)
    (x y : UnitTorus) (hLeft : ∀ u, uvScaledRelativeWeight R 16 (x-u) * ‖F u‖ ≤ M) :
    uvScaledRelativeWeight R 16 (x-y) * ‖∫ u, ∫ v, F u * K (u-v) * G v‖ ≤
      M * (∫ z, uvScaledRelativeWeight R 16 (L := 1) z * ‖K z‖) *
        (∫ v, uvScaledRelativeWeight R 16 (v-y) * ‖G v‖) := by
  let μ : Measure UnitTorus := volume
  let w := uvScaledRelativeWeight R 16 (L := 1)
  let k (z : UnitTorus) : ℝ := w z * ‖K z‖
  let g (v : UnitTorus) : ℝ := w (v-y) * ‖G v‖
  let Q (z : UnitTorus × UnitTorus) : ℂ := F z.1*K (z.1-z.2)*G z.2
  let A (z : UnitTorus × UnitTorus) : ℝ := (M*g z.2)*k (z.1-z.2)
  have hw (z : UnitTorus) : 0 ≤ w z := zero_le_one.trans (uvScaledRelativeWeight_one_le hR 16 z)
  have hk (z : UnitTorus) : 0 ≤ k z := mul_nonneg (hw _) (norm_nonneg _)
  have hg (z : UnitTorus) : 0 ≤ g z := mul_nonneg (hw _) (norm_nonneg _)
  have hWm : Measurable w := (uvScaledRelativeWeight_continuous R 16 1).measurable
  obtain ⟨B,hB⟩ := (isCompact_range (uvScaledRelativeWeight_continuous R 16 1)).bddAbove
  have hWb (z : UnitTorus) : w z ≤ B := hB ⟨z,rfl⟩
  have hB₀ : 0 ≤ B := (hw 0).trans (hWb 0)
  have hQ : Integrable Q (μ.prod μ) := by
    have hMeas : Measurable Q := ((hF.comp measurable_fst).mul (hK.comp (measurable_fst.sub measurable_snd))).mul
      (hG.comp measurable_snd)
    refine (integrable_const (DF*DK*DG)).mono' hMeas.aestronglyMeasurable (.of_forall fun z ↦ ?_)
    simp only [Q,norm_mul]
    exact mul_le_mul (mul_le_mul (hFb z.1) (hKb (z.1-z.2)) (norm_nonneg _) hDF) (hGb z.2)
      (norm_nonneg _) (mul_nonneg hDF hDK)
  have hA : Integrable A (μ.prod μ) := by
    have hkm : Measurable k := hWm.mul hK.norm
    have hgm : Measurable g := (hWm.comp (measurable_id.sub_const _)).mul hG.norm
    have hM' : Measurable A := ((hgm.comp measurable_snd).const_mul M).mul
      (hkm.comp (measurable_fst.sub measurable_snd))
    refine (integrable_const ((M*(B*DG))*(B*DK))).mono' hM'.aestronglyMeasurable (.of_forall fun z ↦ ?_)
    change ‖(M*g z.2)*k (z.1-z.2)‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hM (hg _)) (hk _))]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul (hWb _) (hGb _) (norm_nonneg _) hB₀) hM)
      (mul_le_mul (hWb _) (hKb _) (norm_nonneg _) hB₀) (hk _) (by positivity)
  have hPoint (z : UnitTorus × UnitTorus) : w (x-y)*‖Q z‖ ≤ A z := by
    have hW₁ : w (x-y) ≤ w (x-z.1)*w (z.1-y) := by
      rw [show x-y = (x-z.1)+(z.1-y) by abel]
      exact uvScaledRelativeWeight_add_le hR 16 _ _
    have hW₂ : w (z.1-y) ≤ w (z.1-z.2)*w (z.2-y) := by
      rw [show z.1-y = (z.1-z.2)+(z.2-y) by abel]
      exact uvScaledRelativeWeight_add_le hR 16 _ _
    have hW := hW₁.trans (mul_le_mul_of_nonneg_left hW₂ (hw _))
    refine (mul_le_mul_of_nonneg_right hW (norm_nonneg _)).trans ?_
    simp only [Q,norm_mul]
    calc
      _ = (w (x-z.1)*‖F z.1‖) * (g z.2*k (z.1-z.2)) := by dsimp only [g,k]; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right (hLeft z.1) (mul_nonneg (hg _) (hk _))).trans_eq (by dsimp only [A]; ring)
  calc
    _ = w (x-y)*‖∫ z, Q z ∂(μ.prod μ)‖ := by rw [integral_prod Q hQ]
    _ ≤ w (x-y)*(∫ z,‖Q z‖ ∂(μ.prod μ)) := mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (hw _)
    _ = ∫ z, w (x-y)*‖Q z‖ ∂(μ.prod μ) := (integral_const_mul _ _).symm
    _ ≤ ∫ z, A z ∂(μ.prod μ) := integral_mono (hQ.norm.const_mul _) hA hPoint
    _ = _ := by
      rw [integral_prod_symm A hA]
      have hShift (v : UnitTorus) : (∫ u, (M*g v)*k (u-v)) = (M*g v) * (∫ z, k z) := by
        rw [integral_const_mul, integral_sub_right_eq_self]
      change (∫ v, ∫ u, (M*g v)*k (u-v)) = _
      simp_rw [hShift, mul_assoc (M : ℝ)]
      rw [integral_const_mul, integral_mul_const]
      ring

end FixedMass
