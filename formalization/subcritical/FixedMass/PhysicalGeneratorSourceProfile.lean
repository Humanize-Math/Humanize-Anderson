import FixedMass.PhysicalGeneratorBound
import FixedMass.PhysicalGeneratorRelativeSmoothing
import FixedMass.StationaryCumulantNorm
import PAM4D.WilsonFiniteDuhamelSum

/-! The exact same-scale source estimate in relative coordinates,
including its ordinary arity normalization. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1300000 in
theorem exists_generatorSlot_relative_hierarchy_bound {α : ℝ}
    (hα : 0 < α) (hα₁ : α ≤ 1/4) (k : ℕ) (e : Fin k × Bool ≃ Fin ((2*k-1)+1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      {m r₀ M : ℝ}, 0 ≤ m → ∀ (hr₀ : 0 < r₀) (s : ℝ), Real.exp s*r₀ ≤ 1 → 0 ≤ M →
      ∀ (V : Ω → UnitTorusOperator), (∀ f, Measurable (fun ω ↦ V ω f)) → (∀ ω, ‖V ω‖ ≤ M) →
      let r := Real.exp s*r₀
      let ht := mul_pos hα (cutoffTime_pos hr₀ s)
      let H := cutoffHeatLog m hr₀ s
      let J (i : Fin k) := ordinaryGeneratorSlots V H i
      let q := physicalArityProfile P ht V r 8
      (∀ {I : Type} [Fintype I] a x, physicalHeatCumulant P ht (fun _ : I ↦ V) ((a+·) ∘ x) =
        physicalHeatCumulant P ht (fun _ : I ↦ V) x) →
      (∀ i a x, physicalHeatCumulant P ht (J i) ((a+·) ∘ x) = physicalHeatCumulant P ht (J i) x) →
      ENNReal.ofReal (ordinaryCumulantNorm k r (fun x ↦ ∑ i, physicalRelativeCumulant P ht (J i) e x)) ≤
        ENNReal.ofReal C * ∑ i : Fin k, ordinaryHierarchySlotSource i q := by
  obtain ⟨C,hC,h⟩ := exists_generatorSlot_normalized_bound hα hα₁ 8
  refine ⟨C,hC,?_⟩
  intro Ω _ P _ m r₀ M hm hr₀ s hr₁ hM V hV hB r ht H J q hS hSJ
  have hr : 0 < r := mul_pos (Real.exp_pos _) hr₀
  let G (i : Fin k) := physicalHeatCumulant P ht (J i)
  let F (z : Fin k × Bool → UnitTorus) := ∑ i, G i z
  have hG (i : Fin k) : Measurable (G i) := measurable_physicalHeatCumulant P ht (J i)
    (fun j f ↦ measurable_ordinaryGeneratorSlots_apply V hV H i j f)
  have hF : Measurable F := Finset.measurable_sum _ fun i _ ↦ hG i
  have hFS (a : UnitTorus) (z : Fin k × Bool → UnitTorus) : F (fun j ↦ a+z j) = F z :=
    Finset.sum_congr rfl fun i _ ↦ hSJ i a z
  obtain ⟨hf,B,hb⟩ := physicalGenerator_relative_measurable_bounded P ht hM e V H hV hB
  let w := uvScaledExteriorWeight (n := 2*k-1) (L := 1) r 8
  have hw : Continuous w := uvScaledExteriorWeight_continuous r 8 1
  obtain ⟨D,hD⟩ := (isCompact_range hw).bddAbove
  have hI : Integrable (fun z ↦ w z * ‖F (Fin.cons 0 z ∘ e)‖) := by
    refine (integrable_const (D*B)).mono' (hw.measurable.mul hf.norm).aestronglyMeasurable (.of_forall fun z ↦ ?_)
    have hw₀ : 0 ≤ w z := zero_le_one.trans (uvScaledExteriorWeight_one_le hr 8 z)
    rw [Real.norm_of_nonneg (mul_nonneg hw₀ (norm_nonneg _))]
    exact mul_le_mul (hD (mem_range_self z)) (hb z) (norm_nonneg _) (hw₀.trans (hD (mem_range_self z)))
  have hEq := stationaryOrdinaryProfile_anchoredNorm_eq hr k e F hF hFS hI
  change ENNReal.ofReal (ordinaryCumulantNorm k r (fun z ↦ F (Fin.cons 0 z ∘ e))) ≤ _
  rw [← hEq]
  refine (mul_le_mul_left' (endpointAnchoredNorm_finset_sum_le r 8 Finset.univ G (fun i _ ↦ hG i))
    (aritySpatialScale r k)).trans ?_
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hh := @h Ω (Fin k) _ _ P _ m r₀ M hm hr₀ s hr₁ hM V i hV hB hS
  change aritySpatialScale r (Fintype.card (Fin k))*endpointAnchoredNorm r 8 (G i) ≤
    ENNReal.ofReal C * ordinaryHierarchySlotSource i q at hh
  simpa only [Fintype.card_fin] using hh

end FixedMass

