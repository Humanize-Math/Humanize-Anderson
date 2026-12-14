import FixedMass.PhysicalCumulantTransport
import FixedMass.PhysicalArityProfile

/-! A cumulant jump transports by the relative heat semigroup when both
sides are evaluated at a common physical cutoff with extra heat smoothing. -/

open Filter Function MeasureTheory PAM4D
open scoped ENNReal FixedMass Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem compactRelativeSmoothing4_sub_integrable {n : ℕ} {t : ℝ} (ht : 0 < t)
    {F G : (Fin n → UnitTorus) → ℂ} (hF : Integrable F) (hG : Integrable G) :
    compactRelativeSmoothing4 1 t (fun z ↦ F z - G z) =
      fun x ↦ compactRelativeSmoothing4 1 t F x - compactRelativeSmoothing4 1 t G x := by
  funext x
  let K (z : Fin n → UnitTorus) : ℂ := compactDiagonalProfile4 1 t (x-z)
  have hK : Measurable K := (Complex.continuous_ofReal.measurable.comp
    (compactDiagonalProfile4_measurable 1 t)).comp (measurable_const.sub measurable_id)
  obtain ⟨C,hC⟩ := compactDiagonalProfile4_bounded (n := n) 1 ht
  have hI (J : (Fin n → UnitTorus) → ℂ) (hJ : Integrable J) :
      Integrable (fun z ↦ K z * J z) :=
    (hJ.norm.const_mul C).mono' (hK.aestronglyMeasurable.mul hJ.aestronglyMeasurable)
      (.of_forall fun z ↦ by
        change ‖K z * J z‖ ≤ C * ‖J z‖
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _))
  change (∫ z, K z * (F z-G z)) = (∫ z,K z*F z) - (∫ z,K z*G z)
  simp_rw [mul_sub]
  exact integral_sub (hI _ hF) (hI _ hG)

set_option maxHeartbeats 850000 in
theorem physicalRelativeCumulant_jump_eq_resmooth {Ω₀ Ω₁ I : Type*}
    [MeasurableSpace Ω₀] [MeasurableSpace Ω₁] [Fintype I]
    (P₀ : Measure Ω₀) (P₁ : Measure Ω₁) [IsFiniteMeasure P₀] [IsFiniteMeasure P₁]
    {t d M : ℝ} (ht : 0 < t) (hd : 0 < d) (hM : 0 ≤ M)
    (V₀ : I → Ω₀ → UnitTorusOperator) (V₁ : I → Ω₁ → UnitTorusOperator)
    (hV₀ : ∀ i f, Measurable (fun ω ↦ V₀ i ω f)) (hV₁ : ∀ i f, Measurable (fun ω ↦ V₁ i ω f))
    (hB₀ : ∀ i ω, ‖V₀ i ω‖ ≤ M) (hB₁ : ∀ i ω, ‖V₁ i ω‖ ≤ M)
    {n : ℕ} (e : I × Bool ≃ Fin (n+1))
    (hS₀ : ∀ a x, physicalHeatCumulant P₀ ht V₀ ((a+·) ∘ x) = physicalHeatCumulant P₀ ht V₀ x)
    (hS₁ : ∀ a x, physicalHeatCumulant P₁ ht V₁ ((a+·) ∘ x) = physicalHeatCumulant P₁ ht V₁ x) :
    (fun x ↦ physicalRelativeCumulant P₁ (add_pos hd ht) V₁ e x -
      physicalRelativeCumulant P₀ (add_pos hd ht) V₀ e x) =
        compactRelativeSmoothing4 1 d
          (fun x ↦ physicalRelativeCumulant P₁ ht V₁ e x - physicalRelativeCumulant P₀ ht V₀ e x) := by
  let F₀ := physicalRelativeCumulant P₀ ht V₀ e
  let F₁ := physicalRelativeCumulant P₁ ht V₁ e
  obtain ⟨hm₀,B₀,hb₀⟩ := physicalRelativeCumulant_measurable_bounded P₀ ht hM V₀ e hV₀ hB₀
  obtain ⟨hm₁,B₁,hb₁⟩ := physicalRelativeCumulant_measurable_bounded P₁ ht hM V₁ e hV₁ hB₁
  have hI₀ : Integrable F₀ := (integrable_const B₀).mono' hm₀.aestronglyMeasurable (.of_forall hb₀)
  have hI₁ : Integrable F₁ := (integrable_const B₁).mono' hm₁.aestronglyMeasurable (.of_forall hb₁)
  have hRes₀ := funext (physicalRelativeCumulant_resmooth P₀ hd ht hM V₀ hV₀ hB₀ e hS₀)
  have hRes₁ := funext (physicalRelativeCumulant_resmooth P₁ hd ht hM V₁ hV₁ hB₁ e hS₁)
  rw [hRes₀,hRes₁]
  exact (compactRelativeSmoothing4_sub_integrable hd hI₁ hI₀).symm

set_option maxHeartbeats 1300000 in
theorem physicalRelativeCumulant_jump_scaleTransport {α : ℝ} (hα : 0 < α) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω₀ Ω₁ I : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Ω₁] [Fintype I]
      (P₀ : Measure Ω₀) (P₁ : Measure Ω₁) [IsFiniteMeasure P₀] [IsFiniteMeasure P₁]
      {r R M : ℝ} (hr : 0 < r) (hrR : r < R), 0 ≤ M →
      ∀ (V₀ : I → Ω₀ → UnitTorusOperator) (V₁ : I → Ω₁ → UnitTorusOperator),
      (∀ i f, Measurable (fun ω ↦ V₀ i ω f)) → (∀ i f, Measurable (fun ω ↦ V₁ i ω f)) →
      (∀ i ω, ‖V₀ i ω‖ ≤ M) → (∀ i ω, ‖V₁ i ω‖ ≤ M) →
      ∀ (e : I × Bool ≃ Fin (n+1)) (p : ℤ),
      let ta := mul_pos hα (sq_pos_of_pos hr)
      let tb := mul_pos hα (sq_pos_of_pos (hr.trans hrR))
      (∀ a x, physicalHeatCumulant P₀ ta V₀ ((a+·) ∘ x) = physicalHeatCumulant P₀ ta V₀ x) →
      (∀ a x, physicalHeatCumulant P₁ ta V₁ ((a+·) ∘ x) = physicalHeatCumulant P₁ ta V₁ x) →
      scaledCumulantNorm p R (fun x ↦ physicalRelativeCumulant P₁ tb V₁ e x -
        physicalRelativeCumulant P₀ tb V₀ e x) ≤ C*(R/r)^p *
          scaledCumulantNorm p r (fun x ↦ physicalRelativeCumulant P₁ ta V₁ e x -
            physicalRelativeCumulant P₀ ta V₀ e x) := by
  obtain ⟨C,hC,h⟩ := scaledCumulantNorm_heatTransport (n := n) (L := 1) hα
  refine ⟨C,hC,?_⟩
  intro Ω₀ Ω₁ I _ _ _ P₀ P₁ _ _ r R M hr hrR hM V₀ V₁ hV₀ hV₁ hB₀ hB₁ e p ta tb hS₀ hS₁
  let τ := α * (R^2-r^2)
  have hτ : 0 < τ := mul_pos hα (sub_pos.mpr (pow_lt_pow_left₀ hrR hr.le (by decide)))
  have htEq : α*R^2 = τ+α*r^2 := by dsimp only [τ]; ring
  have hA₀ : physicalRelativeCumulant P₀ tb V₀ e = physicalRelativeCumulant P₀ (add_pos hτ ta) V₀ e := by
    exact congrArg (fun G ↦ fun x ↦ G (Fin.cons 0 x ∘ e))
      (physicalHeatCumulant_eq_of_time_eq P₀ tb (add_pos hτ ta) htEq V₀)
  have hA₁ : physicalRelativeCumulant P₁ tb V₁ e = physicalRelativeCumulant P₁ (add_pos hτ ta) V₁ e := by
    exact congrArg (fun G ↦ fun x ↦ G (Fin.cons 0 x ∘ e))
      (physicalHeatCumulant_eq_of_time_eq P₁ tb (add_pos hτ ta) htEq V₁)
  let F₀ := physicalRelativeCumulant P₀ ta V₀ e
  let F₁ := physicalRelativeCumulant P₁ ta V₁ e
  obtain ⟨hm₀,B₀,hb₀⟩ := physicalRelativeCumulant_measurable_bounded P₀ ta hM V₀ e hV₀ hB₀
  obtain ⟨hm₁,B₁,hb₁⟩ := physicalRelativeCumulant_measurable_bounded P₁ ta hM V₁ e hV₁ hB₁
  rw [hA₀,hA₁,physicalRelativeCumulant_jump_eq_resmooth P₀ P₁ ta hτ hM V₀ V₁ hV₀ hV₁ hB₀ hB₁ e hS₀ hS₁]
  exact h hr hrR p (fun x ↦ F₁ x-F₀ x) (hm₁.sub hm₀) (fun x ↦
    (norm_sub_le _ _).trans (add_le_add (hb₁ x) (hb₀ x)))

end FixedMass

