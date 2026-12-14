import FixedMass.RareMarkedLocalEnergy
import FixedMass.RareWeakLocalMass

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal InnerProductSpace FixedMass Topology

noncomputable section
namespace FixedMass

theorem rare_cutoff_pairing_error_le {E : Set (Coordinates 4)} (hE : MeasurableSet E)
    {χ : Coordinates 4 → ℝ} (hχ : Measurable χ) (h₀ : ∀ x, 0 ≤ χ x) (h₁ : ∀ x, χ x ≤ 1)
    (hPlateau : ∀ x ∈ E, χ x = 1) (w u : EuclideanRealL2) :
    let M := rareEuclideanCutoffMultiplication χ hχ h₀ h₁
    ‖⟪w,u⟫_ℝ-⟪w,M u⟫_ℝ‖ ≤ ‖rareL2Cutoff hE.compl w‖*‖u‖ := by
  intro M
  let v := u-M u
  let χ' (x : Coordinates 4) := 1-χ x
  have hm : Measurable χ' := measurable_const.sub hχ
  have h₀' (x : Coordinates 4) : 0 ≤ χ' x := sub_nonneg.mpr (h₁ x)
  have h₁' (x : Coordinates 4) : χ' x ≤ 1 := sub_le_self _ (h₀ x)
  have hv : ⇑v =ᵐ[volume] fun x ↦ χ' x*u x := by
    filter_upwards [Lp.coeFn_sub u (M u),rareEuclideanCutoffMultiplication_coe χ hχ h₀ h₁ u] with x hx h
    change v x = _
    rw [show v x = _ from hx,Pi.sub_apply,h]
    dsimp only [χ']
    ring
  have hC : rareL2Cutoff hE.compl v = v := by
    apply Lp.ext
    filter_upwards [rareL2Cutoff_coe hE.compl v,hv] with x hx hvx
    rw [hx]
    by_cases h : x ∈ E
    · rw [indicator_of_not_mem (show x ∉ Eᶜ from not_not.mpr h),hvx,show χ' x = 0 by
        dsimp only [χ']; rw [hPlateau x h,sub_self],zero_mul]
    · rw [indicator_of_mem (show x ∈ Eᶜ from h)]
  have hV : ‖v‖ ≤ ‖u‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hv] with x hx
    rw [hx,norm_mul,Real.norm_of_nonneg (h₀' x)]
    exact mul_le_of_le_one_left (norm_nonneg _) (h₁' x)
  rw [← inner_sub_right,← show rareL2Cutoff hE.compl v = u-M u from hC,rareL2Cutoff_inner]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hV (norm_nonneg _))

end FixedMass
