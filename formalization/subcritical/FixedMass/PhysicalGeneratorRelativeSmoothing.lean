import FixedMass.PhysicalGeneratorSymmetry
import FixedMass.PhysicalKernelSmoothing
import FixedMass.PhysicalArityProfile

/-! Exact relative heat transport of the sum of all generator insertions.
All operator slots are frozen at the same screened clock value. -/

open Filter Function MeasureTheory PAM4D
open scoped ENNReal FixedMass Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem compactRelativeSmoothing4_finset_sum_integrable {I : Type*} {n : ℕ} {t : ℝ}
    (ht : 0 < t) (S : Finset I) (F : I → (Fin n → UnitTorus) → ℂ)
    (hF : ∀ i ∈ S, Integrable (F i)) :
    compactRelativeSmoothing4 1 t (fun z ↦ ∑ i ∈ S, F i z) =
      fun x ↦ ∑ i ∈ S, compactRelativeSmoothing4 1 t (F i) x := by
  funext x
  let K (z : Fin n → UnitTorus) : ℂ := compactDiagonalProfile4 1 t (x-z)
  have hK : Measurable K := (Complex.continuous_ofReal.measurable.comp
    (compactDiagonalProfile4_measurable 1 t)).comp (measurable_const.sub measurable_id)
  obtain ⟨C,hC⟩ := compactDiagonalProfile4_bounded (n := n) 1 ht
  have hI : ∀ i ∈ S, Integrable (fun z ↦ K z * F i z) := by
    intro i hi
    refine ((hF i hi).norm.const_mul C).mono' (hK.aestronglyMeasurable.mul (hF i hi).aestronglyMeasurable)
      (.of_forall fun z ↦ ?_)
    change ‖K z * F i z‖ ≤ C * ‖F i z‖
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)
  change (∫ z, K z * ∑ i ∈ S, F i z) = ∑ i ∈ S, ∫ z,K z*F i z
  simp_rw [Finset.mul_sum]
  exact integral_finset_sum S hI

theorem ordinaryGeneratorSlots_norm_le {Ω I : Type*} [Fintype I] {M : ℝ} (hM : 0 ≤ M)
    (V : Ω → UnitTorusOperator) (H : UnitTorusOperator) (hB : ∀ ω, ‖V ω‖ ≤ M)
    (i j : I) (ω : Ω) : ‖ordinaryGeneratorSlots V H i j ω‖ ≤ M+M*‖H‖*M := by
  by_cases hji : j = i
  · subst j
    simp only [ordinaryGeneratorSlots,Function.update_self]
    refine ((norm_mul_le _ _).trans (mul_le_mul
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hB ω) (norm_nonneg _)))
      (hB ω) (norm_nonneg _) (by positivity))).trans ?_
    exact le_add_of_nonneg_left hM
  · have hEq : ordinaryGeneratorSlots V H i j = V := by
      unfold ordinaryGeneratorSlots
      exact Function.update_of_ne hji _ _
    rw [hEq]
    exact (hB ω).trans (le_add_of_nonneg_right (show 0 ≤ M*‖H‖*M by positivity))

set_option maxHeartbeats 850000 in
theorem physicalGenerator_relative_measurable_bounded {Ω I : Type*}
    [MeasurableSpace Ω] [Fintype I] (P : Measure Ω) [IsFiniteMeasure P] {t M : ℝ}
    (ht : 0 < t) (hM : 0 ≤ M) {n : ℕ} (e : I × Bool ≃ Fin (n+1))
    (V : Ω → UnitTorusOperator) (H : UnitTorusOperator)
    (hV : ∀ f, Measurable (fun ω ↦ V ω f)) (hB : ∀ ω, ‖V ω‖ ≤ M) :
    let F (z : Fin n → UnitTorus) := ∑ i, physicalRelativeCumulant P ht (ordinaryGeneratorSlots V H i) e z
    Measurable F ∧ ∃ C : ℝ, ∀ z, ‖F z‖ ≤ C := by
  intro F
  let D := M+M*‖H‖*M
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  let G (i : I) := physicalRelativeCumulant P ht (ordinaryGeneratorSlots V H i) e
  have hG (i : I) : Measurable (G i) ∧ ∃ B : ℝ, ∀ z, ‖G i z‖ ≤ B :=
    physicalRelativeCumulant_measurable_bounded P ht hD _ e
      (fun j f ↦ measurable_ordinaryGeneratorSlots_apply V hV H i j f)
      (ordinaryGeneratorSlots_norm_le hM V H hB i)
  choose B hB' using fun i : I ↦ (hG i).2
  exact ⟨Finset.measurable_sum _ fun i _ ↦ (hG i).1,∑ i, B i,fun z ↦
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ hB' i z)⟩

set_option maxHeartbeats 850000 in
theorem physicalGenerator_relative_resmooth {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (P : Measure Ω) [IsFiniteMeasure P] {t d M : ℝ}
    (ht : 0 < t) (hd : 0 < d) (hM : 0 ≤ M) {n : ℕ} (e : I × Bool ≃ Fin (n+1))
    (V : Ω → UnitTorusOperator) (H : UnitTorusOperator)
    (hV : ∀ f, Measurable (fun ω ↦ V ω f)) (hB : ∀ ω, ‖V ω‖ ≤ M)
    (hS : ∀ (i : I) a x, physicalHeatCumulant P ht (ordinaryGeneratorSlots V H i) ((a+·) ∘ x) =
      physicalHeatCumulant P ht (ordinaryGeneratorSlots V H i) x) :
    (fun z ↦ ∑ i, physicalRelativeCumulant P (add_pos hd ht) (ordinaryGeneratorSlots V H i) e z) =
      compactRelativeSmoothing4 1 d (fun z ↦ ∑ i, physicalRelativeCumulant P ht (ordinaryGeneratorSlots V H i) e z) := by
  let D := M+M*‖H‖*M
  let G (i : I) := ordinaryGeneratorSlots V H i
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hG (i j : I) (ω : Ω) : ‖G i j ω‖ ≤ D := ordinaryGeneratorSlots_norm_le hM V H hB i j ω
  have hGm (i j : I) (f : UnitTorusL2) : Measurable (fun ω ↦ G i j ω f) :=
    measurable_ordinaryGeneratorSlots_apply V hV H i j f
  have hI (i : I) : Integrable (physicalRelativeCumulant P ht (G i) e) := by
    obtain ⟨hm,B,hB'⟩ := physicalRelativeCumulant_measurable_bounded P ht hD (G i) e (hGm i) (hG i)
    exact (integrable_const B).mono' hm.aestronglyMeasurable (.of_forall hB')
  rw [compactRelativeSmoothing4_finset_sum_integrable hd _ _ (fun i _ ↦ hI i)]
  funext z
  apply Finset.sum_congr rfl
  intro i _
  exact physicalRelativeCumulant_resmooth P hd ht hD (G i) (hGm i) (hG i) e (hS i) z

end FixedMass

