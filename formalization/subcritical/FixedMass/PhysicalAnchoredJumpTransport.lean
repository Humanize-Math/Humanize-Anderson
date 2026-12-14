import FixedMass.PhysicalCumulantJumpTransport
import FixedMass.PhysicalAnchoredTransport

/-! The normalized complete endpoint norm of a physical jump, matched
to the relative-coordinate jump estimate. -/

open Filter Function MeasureTheory PAM4D
open scoped ENNReal FixedMass Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 850000 in
theorem physicalHeatCumulant_jump_anchoredNorm_eq {Ω₀ Ω₁ : Type*}
    [MeasurableSpace Ω₀] [MeasurableSpace Ω₁] (P₀ : Measure Ω₀) (P₁ : Measure Ω₁)
    [IsFiniteMeasure P₀] [IsFiniteMeasure P₁] {t r M : ℝ} (ht : 0 < t) (hr : 0 < r)
    (hM : 0 ≤ M) (k : ℕ) (e : Fin k × Bool ≃ Fin ((2*k-1)+1))
    (V₀ : Fin k → Ω₀ → UnitTorusOperator) (V₁ : Fin k → Ω₁ → UnitTorusOperator)
    (hV₀ : ∀ i f, Measurable (fun ω ↦ V₀ i ω f)) (hV₁ : ∀ i f, Measurable (fun ω ↦ V₁ i ω f))
    (hB₀ : ∀ i ω, ‖V₀ i ω‖ ≤ M) (hB₁ : ∀ i ω, ‖V₁ i ω‖ ≤ M)
    (hS₀ : ∀ a x, physicalHeatCumulant P₀ ht V₀ ((a+·) ∘ x) = physicalHeatCumulant P₀ ht V₀ x)
    (hS₁ : ∀ a x, physicalHeatCumulant P₁ ht V₁ ((a+·) ∘ x) = physicalHeatCumulant P₁ ht V₁ x) :
    let F (z : Fin k × Bool → UnitTorus) := physicalHeatCumulant P₁ ht V₁ z - physicalHeatCumulant P₀ ht V₀ z
    let G (z : Fin (2*k-1) → UnitTorus) := physicalRelativeCumulant P₁ ht V₁ e z -
      physicalRelativeCumulant P₀ ht V₀ e z
    aritySpatialScale r k * endpointAnchoredNorm r 8 F = ENNReal.ofReal (ordinaryCumulantNorm k r G) := by
  intro F G
  have hFm : Measurable F := (measurable_physicalHeatCumulant P₁ ht V₁ hV₁).sub
    (measurable_physicalHeatCumulant P₀ ht V₀ hV₀)
  have hFS (a : UnitTorus) (z : Fin k × Bool → UnitTorus) : F (fun j ↦ a+z j) = F z := by
    change physicalHeatCumulant P₁ ht V₁ ((a+·) ∘ z) - physicalHeatCumulant P₀ ht V₀ ((a+·) ∘ z) = _
    rw [hS₀,hS₁]
  have hEq : orderedAnchoredProfile F (e.symm 0) (physicalOtherEndpointOrder e) = G := by
    have h₀ := orderedAnchoredProfile_physical_eq P₀ ht V₀ e
    have h₁ := orderedAnchoredProfile_physical_eq P₁ ht V₁ e
    funext z
    exact congrArg₂ (·-·) (congrFun h₁ z) (congrFun h₀ z)
  have hJ₀ := integrable_weighted_physicalRelativeCumulant_of_operator_bound P₀ ht hr hM V₀ hV₀ hB₀ e
  have hJ₁ := integrable_weighted_physicalRelativeCumulant_of_operator_bound P₁ ht hr hM V₁ hV₁ hB₁ e
  let w := uvScaledExteriorWeight (n := 2*k-1) (L := 1) r 8
  have hw (z : Fin (2*k-1) → UnitTorus) : 0 ≤ w z :=
    zero_le_one.trans (uvScaledExteriorWeight_one_le hr 8 z)
  have hGm : Measurable G := (measurable_physicalRelativeCumulant P₁ ht V₁ e hV₁).sub
    (measurable_physicalRelativeCumulant P₀ ht V₀ e hV₀)
  have hI : Integrable (fun z ↦ w z * ‖G z‖) := by
    refine (hJ₁.add hJ₀).mono' ((uvScaledExteriorWeight_continuous r 8 1).measurable.mul
      hGm.norm).aestronglyMeasurable (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hw z) (norm_nonneg _))]
    exact (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (hw z)).trans_eq (mul_add _ _ _)
  have h := endpointAnchoredNorm_eq_uvWeightedL1 hr 8 F hFm hFS (e.symm 0) (physicalOtherEndpointOrder e)
    (by simpa only [hEq] using hI)
  rw [h,hEq]
  unfold aritySpatialScale ordinaryCumulantNorm scaledCumulantNorm uvWeightedL1
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _),← Real.rpow_intCast r (4-2*(k : ℤ))]
  push_cast <;> rfl

end FixedMass

