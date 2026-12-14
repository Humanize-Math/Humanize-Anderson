import FixedMass.CumulantNormAlgebra

/-! Coefficient variation in a jump of the third cumulant defect. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass Classical

noncomputable section
namespace FixedMass

local instance thirdDefectJumpUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem ordinaryThirdDefect_jump_norm_le {R : ℝ} (hR : 0 < R)
    {F₀ F₁ W : (Fin 5 → UnitTorus) → ℂ}
    (hF : Integrable (fun z ↦ F₁ z-F₀ z)) (hW : Integrable W) (b₀ b₁ : ℂ) :
    ordinaryCumulantNorm 3 R (fun z ↦ (F₁ z-b₁^2*W z)-(F₀ z-b₀^2*W z)) ≤
      ordinaryCumulantNorm 3 R (fun z ↦ F₁ z-F₀ z)+
        (‖b₀‖+‖b₁‖)*‖b₁-b₀‖*ordinaryCumulantNorm 3 R W := by
  let c := b₀^2-b₁^2
  have he : (fun z ↦ (F₁ z-b₁^2*W z)-(F₀ z-b₀^2*W z)) =
      fun z ↦ (F₁ z-F₀ z)+c*W z := by funext z; dsimp only [c]; ring
  rw [he]
  have h := scaledCumulantNorm_add_le hR (4-2*(3:ℤ)) hF (hW.const_mul c)
  rw [scaledCumulantNorm_const_mul] at h
  have hCoeff : ‖c‖ ≤ (‖b₀‖+‖b₁‖)*‖b₁-b₀‖ := by
    change ‖b₀^2-b₁^2‖ ≤ _
    rw [show b₀^2-b₁^2 = (b₀+b₁)*(-(b₁-b₀)) by ring,norm_mul,norm_neg]
    exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (norm_nonneg _)
  exact h.trans (add_le_add_left (mul_le_mul_of_nonneg_right hCoeff
    (scaledCumulantNorm_nonneg hR (4-2*(3:ℤ)) W)) _)

theorem scaledCumulantNorm_integral_le {n : ℕ} {r : ℝ} (hr : 0 < r) (p : ℤ)
    {F : (Fin n → UnitTorus) → ℂ} (hF : Integrable F) :
    r^p*‖∫ z,F z‖ ≤ scaledCumulantNorm p r F := by
  let U := Fin n → UnitTorus
  let w := uvScaledExteriorWeight (n := n) (L := 1) r 8
  have hw (z : U) : 1 ≤ w z := uvScaledExteriorWeight_one_le hr 8 z
  have hc : Continuous w := uvScaledExteriorWeight_continuous r 8 1
  obtain ⟨A,hA⟩ := (isCompact_range hc).bddAbove
  have hI : Integrable (fun z ↦ w z*‖F z‖) := by
    refine (hF.norm.const_mul A).mono' (hc.measurable.aestronglyMeasurable.mul hF.norm.aestronglyMeasurable)
      (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (zero_le_one.trans (hw z)) (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_right (hA (mem_range_self z)) (norm_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (zpow_nonneg hr.le _)
  exact (norm_integral_le_integral_norm F).trans (integral_mono hF.norm hI fun z ↦
    le_mul_of_one_le_left (norm_nonneg _) (hw z))

theorem ordinaryCumulantNorm_two_integral_le {r : ℝ} (hr : 0 < r)
    {F : (Fin 3 → UnitTorus) → ℂ} (hF : Integrable F) :
    ‖∫ z,F z‖ ≤ ordinaryCumulantNorm 2 r F := by
  simpa only [ordinaryCumulantNorm,show (4-2*(2:ℤ)) = 0 by decide,zpow_zero,one_mul] using
    scaledCumulantNorm_integral_le hr (4-2*(2:ℤ)) hF

end FixedMass
