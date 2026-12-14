import FixedMass.PhysicalMarkedTreeClockBounds
import FixedMass.CumulantNormAlgebra

/-! The mixed defect jump is bounded by the actual covariance jump
and by the change of its two scalar coefficients. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1300000 in
theorem exists_physicalMarkedMixedDefect_jump_norm_le {α : ℝ} (hα : 0 < α) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {r R : ℝ}, 0 < r → r ≤ R →
      ∀ (F₀ F₁ : (Fin 3 → UnitTorus) → ℂ), Integrable F₀ → Integrable F₁ →
      ∀ (b₀ b₁ j₀ j₁ : ℂ),
      let W := physicalMarkedMixedTreeFixedHeat true (α*R^2) (r^2)
      let E₀ := F₀-(b₀*j₀) • W
      let E₁ := F₁-(b₁*j₁) • W
      scaledCumulantNorm (-2) R (E₁-E₀) ≤
        scaledCumulantNorm (-2) R (F₁-F₀)+B*(r/R)^2*(‖b₁-b₀‖*‖j₁‖+‖b₀‖*‖j₁-j₀‖) := by
  obtain ⟨B,hB,hTree⟩ := exists_physicalMarkedTree_clockBounds hα
  refine ⟨B,hB,?_⟩
  intro r R hr hrR F₀ F₁ hF₀ hF₁ b₀ b₁ j₀ j₁ W E₀ E₁
  have hR : 0 < R := hr.trans_le hrR
  have ht : 0 < α*R^2 := mul_pos hα (sq_pos_of_pos hR)
  letI (flip : Bool) : IsFiniteMeasure (physicalMarkedMixedRaw (r^2) true flip) :=
    physicalMarkedMixedRaw_isFiniteMeasure (r^2) true flip
  have hW : Continuous W := (compactRelativeMeasureSmoothing4_continuous_constant ht
    (physicalMarkedMixedRaw (r^2) true false)).add
      (compactRelativeMeasureSmoothing4_continuous_constant ht (physicalMarkedMixedRaw (r^2) true true))
  have hWI : Integrable W := hW.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let c := b₀*j₀-b₁*j₁
  have hEq : E₁-E₀ = fun z => (F₁-F₀) z+c*W z := by
    funext z
    simp only [E₀,E₁,c,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
    ring
  have hC : ‖c‖ ≤ ‖b₁-b₀‖*‖j₁‖+‖b₀‖*‖j₁-j₀‖ := by
    have h : c = -((b₁-b₀)*j₁+b₀*(j₁-j₀)) := by dsimp only [c]; ring
    rw [h,norm_neg]
    exact (norm_add_le _ _).trans_eq (by rw [norm_mul,norm_mul])
  rw [hEq]
  refine (scaledCumulantNorm_add_le hR (-2) (hF₁.sub hF₀) (hWI.const_mul c)).trans ?_
  rw [scaledCumulantNorm_const_mul]
  apply add_le_add_left
  have hTreeW : scaledCumulantNorm (-2) R W ≤ B*(r/R)^2 :=
    (le_add_of_nonneg_right (scaledCumulantNorm_nonneg hR (-2)
      (physicalMarkedMixedTreeFixedHeatDerivative true (α*R^2) (r^2)))).trans (hTree hr hrR true)
  exact (mul_le_mul hC hTreeW (scaledCumulantNorm_nonneg hR _ _)
    (by positivity)).trans_eq (mul_comm _ _)

end FixedMass
