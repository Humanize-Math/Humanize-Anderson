import FixedMass.RegionalScreenedKernelSlot

/-! Uniform normalized kernel comparison over all second endpoints,
by spatial decay when the second endpoint lies beyond the common ball. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1300000 in
theorem exists_scaledScreenedKernelSlot_local_agreement {m δ α : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) :
    ∃ D C γ : ℝ, 0 ≤ D ∧ 0 ≤ C ∧ 0 < γ ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {r R : ℝ} (hr : 0 < r),
      r ≤ 1 → 2 * Real.pi * r ≤ 1 → 4 * (α * r ^ 2) ≤ 1 → r ≤ R / (32 * Real.pi) →
      ∀ (marked : Bool) (U V : ScreeningPotentialSection Ω) (ω η : Ω),
      physicalScreeningGapAt m hm hr δ (U.operator ω) →
      physicalScreeningGapAt m hm hr δ (V.operator η) →
      ∀ x y : UnitTorus,
      ‖scaledScreenedKernelSlot hm hr hα marked U x y ω‖ ≤ D ∧
      ‖scaledScreenedKernelSlot hm hr hα marked V x y η‖ ≤ D ∧
      ((∀ᵐ w ∂(volume : Measure UnitTorus), w ∈ Metric.closedBall x R →
          V.value (η,w) = U.value (ω,w)) →
        ‖scaledScreenedKernelSlot hm hr hα marked U x y ω - scaledScreenedKernelSlot hm hr hα marked V x y η‖ ≤
          C * Real.exp (-γ*(R/r))) := by
  obtain ⟨D,g,hD,hg,hDecay⟩ := exists_scaledScreenedKernelSlot_decay hm hδ hα
  obtain ⟨A,γ₀,hA,hγ₀,hV⟩ := exists_physicalHeatSmoothedKernel_comparison_uniform hm hδ hα
  obtain ⟨B,γ₁,hB,hγ₁,hJ⟩ := exists_physicalHeatSmoothedMarkedKernel_comparison_uniform hm hδ hα
  let C := max (2*D) (max A B)
  let γ := min (g/(32*Real.pi)) (min γ₀ γ₁)
  have hC : 0 ≤ C := (by positivity : 0 ≤ 2*D).trans (le_max_left _ _)
  have hπ : 0 < 32*Real.pi := by positivity
  have hγ : 0 < γ := lt_min (div_pos hg hπ) (lt_min hγ₀ hγ₁)
  refine ⟨D,C,γ,hD,hC,hγ,?_⟩
  intro Ω _ r R hr hr₁ hπr hTime hRadius marked U V ω η hU hV' x y
  have hR : 0 < R := (div_pos_iff_of_pos_right hπ).mp (hr.trans_le hRadius)
  have hUpper := hDecay hr hr₁ hπr hTime marked U ω hU x y
  have hLower := hDecay hr hr₁ hπr hTime marked V η hV' x y
  have hExp : Real.exp (-g*(dist x y/r)) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hg.le) (div_nonneg dist_nonneg hr.le))
  refine ⟨hUpper.trans (mul_le_of_le_one_right hD hExp),hLower.trans (mul_le_of_le_one_right hD hExp),?_⟩
  intro hAgree
  by_cases hFar : R/(32*Real.pi) ≤ dist x y
  · have hExp' : Real.exp (-g*(dist x y/r)) ≤ Real.exp (-γ*(R/r)) := by
      apply Real.exp_le_exp.mpr
      have hOne := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hFar hr.le) hg.le
      have hTwo := mul_le_mul_of_nonneg_right (min_le_left (g/(32*Real.pi)) (min γ₀ γ₁)) (div_nonneg hR.le hr.le)
      have hReorder : g*(R/(32*Real.pi)/r) = (g/(32*Real.pi))*(R/r) := by ring
      rw [hReorder] at hOne
      linarith only [hOne,hTwo]
    calc
      _ ≤ D * Real.exp (-g*(dist x y/r)) + D * Real.exp (-g*(dist x y/r)) :=
        (norm_sub_le _ _).trans (add_le_add hUpper hLower)
      _ = (2*D) * Real.exp (-g*(dist x y/r)) := by ring
      _ ≤ _ := mul_le_mul (le_max_left _ _) hExp' (Real.exp_nonneg _) hC
  · have hx : dist x x ≤ R/(32*Real.pi) := by rw [dist_self]; exact div_nonneg hR.le hπ.le
    have hy : dist y x ≤ R/(32*Real.pi) := by rw [dist_comm]; exact (lt_of_not_ge hFar).le
    have hExpCompare {a : ℝ} (ha : γ ≤ a) : Real.exp (-a*(R/r)) ≤ Real.exp (-γ*(R/r)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg ha) (div_nonneg hR.le hr.le))
    cases marked
    · have h := hV hr hr₁ hπr hTime hRadius x x y hx hy U V ω η hU hV' hAgree
      simp only [scaledScreenedKernelSlot,Bool.false_eq_true,if_false,scaledEffectiveKernelSlot,← mul_sub,
        norm_mul,Complex.norm_real,Real.norm_of_nonneg (pow_nonneg hr.le 6)]
      calc
        _ ≤ r^6 * (A * r⁻¹ ^ 6 * Real.exp (-γ₀ * (R/r))) := mul_le_mul_of_nonneg_left h (pow_nonneg hr.le 6)
        _ = A * Real.exp (-γ₀ * (R/r)) := by field_simp [hr.ne']
        _ ≤ _ := mul_le_mul ((le_max_left A B).trans (le_max_right _ _))
          (hExpCompare ((min_le_right _ _).trans (min_le_left _ _))) (Real.exp_nonneg _) hC
    · have h := hJ hr hr₁ hπr hTime hRadius x x y hx hy U V ω η hU hV' hAgree
      simp only [scaledScreenedKernelSlot,if_true,scaledMarkedKernelSlot,← mul_sub,
        norm_mul,Complex.norm_real,Real.norm_of_nonneg (pow_nonneg hr.le 4)]
      calc
        _ ≤ r^4 * (B * r⁻¹ ^ 4 * Real.exp (-γ₁ * (R/r))) := mul_le_mul_of_nonneg_left h (pow_nonneg hr.le 4)
        _ = B * Real.exp (-γ₁ * (R/r)) := by field_simp [hr.ne']
        _ ≤ _ := mul_le_mul ((le_max_right A B).trans (le_max_right _ _))
          (hExpCompare ((min_le_right _ _).trans (min_le_right _ _))) (Real.exp_nonneg _) hC

end FixedMass
