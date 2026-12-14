import FixedMass.PhysicalCumulantJumpTransport
import FixedMass.ProjectedCumulantJumpDecay

/-! The even projected physical jump has two extra powers of decay
when it is transported to the output radius. -/

open Filter Function MeasureTheory PAM4D
open scoped ENNReal FixedMass Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1300000 in
theorem physicalRelativeCumulant_projected_jump_scaleTransport {α : ℝ} (hα : 0 < α) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω₀ Ω₁ I : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Ω₁] [Fintype I]
      (P₀ : Measure Ω₀) (P₁ : Measure Ω₁) [IsFiniteMeasure P₀] [IsFiniteMeasure P₁]
      {r R M : ℝ} (hr : 0 < r) (hrR : r < R), 0 ≤ M →
      ∀ (V₀ : I → Ω₀ → UnitTorusOperator) (V₁ : I → Ω₁ → UnitTorusOperator),
      (∀ i f, Measurable (fun ω ↦ V₀ i ω f)) → (∀ i f, Measurable (fun ω ↦ V₁ i ω f)) →
      (∀ i ω, ‖V₀ i ω‖ ≤ M) → (∀ i ω, ‖V₁ i ω‖ ≤ M) →
      ∀ (e : I × Bool ≃ Fin (n+1)) (p : ℤ),
      let ta := mul_pos hα (sq_pos_of_pos hr)
      let tb := mul_pos hα (sq_pos_of_pos (hr.trans hrR))
      let F (z : Fin n → UnitTorus) := physicalRelativeCumulant P₁ ta V₁ e z -
        physicalRelativeCumulant P₀ ta V₀ e z
      let G (z : Fin n → UnitTorus) := physicalRelativeCumulant P₁ tb V₁ e z -
        physicalRelativeCumulant P₀ tb V₀ e z
      (∀ a x, physicalHeatCumulant P₀ ta V₀ ((a+·) ∘ x) = physicalHeatCumulant P₀ ta V₀ x) →
      (∀ a x, physicalHeatCumulant P₁ ta V₁ ((a+·) ∘ x) = physicalHeatCumulant P₁ ta V₁ x) →
      (∀ x, F (-x) = F x) →
      scaledCumulantNorm p R (removeCumulantDiagonal (α*R^2) G) ≤
        (C*(r/R)^2)*(R/r)^p*scaledCumulantNorm p r (removeCumulantDiagonal (α*r^2) F) := by
  obtain ⟨C,hC,h⟩ := projectedCumulant_scaleTransport_of_exact hα n
  refine ⟨C,hC,?_⟩
  intro Ω₀ Ω₁ I _ _ _ P₀ P₁ _ _ r R M hr hrR hM V₀ V₁ hV₀ hV₁ hB₀ hB₁ e p ta tb F G hS₀ hS₁ hEven
  let d := α*(R^2-r^2)
  have hd : 0 < d := mul_pos hα (sub_pos.mpr (pow_lt_pow_left₀ hrR hr.le (by decide)))
  have htEq : α*R^2 = d+α*r^2 := by dsimp only [d]; ring
  have hEq₀ : physicalRelativeCumulant P₀ tb V₀ e =
      physicalRelativeCumulant P₀ (add_pos hd ta) V₀ e :=
    congrArg (fun K ↦ fun x ↦ K (Fin.cons 0 x ∘ e)) (physicalHeatCumulant_eq_of_time_eq
      P₀ tb (add_pos hd ta) htEq V₀)
  have hEq₁ : physicalRelativeCumulant P₁ tb V₁ e =
      physicalRelativeCumulant P₁ (add_pos hd ta) V₁ e :=
    congrArg (fun K ↦ fun x ↦ K (Fin.cons 0 x ∘ e)) (physicalHeatCumulant_eq_of_time_eq
      P₁ tb (add_pos hd ta) htEq V₁)
  have hG : G = compactRelativeSmoothing4 1 d F := by
    dsimp only [G,F]
    rw [hEq₀,hEq₁]
    exact physicalRelativeCumulant_jump_eq_resmooth P₀ P₁ ta hd hM V₀ V₁ hV₀ hV₁ hB₀ hB₁ e hS₀ hS₁
  obtain ⟨hm₀,B₀,hb₀⟩ := physicalRelativeCumulant_measurable_bounded P₀ ta hM V₀ e hV₀ hB₀
  obtain ⟨hm₁,B₁,hb₁⟩ := physicalRelativeCumulant_measurable_bounded P₁ ta hM V₁ e hV₁ hB₁
  exact h hr hrR p F G (hm₁.sub hm₀) (fun x ↦ (norm_sub_le _ _).trans (add_le_add (hb₁ x) (hb₀ x)))
    hEven hG

end FixedMass

