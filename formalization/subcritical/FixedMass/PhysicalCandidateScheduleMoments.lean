import FixedMass.PhysicalCandidateCountSecondMoment
import Mathlib.Algebra.Order.Chebyshev

/-! First and second moments of the total candidate count at any finite
collection of physical rates, including an interpolated current rate. -/

open Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

noncomputable section
namespace FixedMass

private theorem measurePreserving_pi_probability_eval
    {I X : Type*} [Fintype I] [MeasurableSpace X] (μ : I → Measure X)
    [∀ i, IsProbabilityMeasure (μ i)] (i : I) :
    MeasurePreserving (fun w : I → X ↦ w i) (Measure.pi μ) (μ i) := by
  classical
  refine ⟨measurable_pi_apply i,Measure.ext fun T hT ↦ ?_⟩
  have hEq : (fun w : I → X ↦ w i) ⁻¹' T =
      univ.pi (fun j ↦ if j = i then T else univ) := by
    ext w
    simp only [mem_preimage,mem_pi,mem_univ,true_implies]
    constructor
    · intro h j
      by_cases hj : j = i
      · subst j
        simpa using h
      · simp [hj]
    · intro h
      simpa using h i
  rw [Measure.map_apply (measurable_pi_apply i) hT,hEq,Measure.pi_pi,
    Finset.prod_eq_single i (fun j _ hj ↦ by simp [hj]) (fun hi ↦ (hi (Finset.mem_univ i)).elim)]
  simp

theorem integral_schedule_poissonCandidates_count_real
    {I X : Type*} [Fintype I] [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (r : I → ℝ≥0) :
    (∫ w : I → CandidateConfiguration X, ∑ i, ((w i).1 : ℝ)
      ∂Measure.pi (fun i ↦ poissonCandidates μ (r i))) = ∑ i, (r i : ℝ) := by
  let ν (i : I) := poissonCandidates μ (r i)
  let P := Measure.pi ν
  have hEval (i : I) : MeasurePreserving (fun w : I → CandidateConfiguration X ↦ w i) P (ν i) :=
    measurePreserving_pi_probability_eval ν i
  have hInt (i : I) : Integrable (fun w : I → CandidateConfiguration X ↦ ((w i).1 : ℝ)) P := by
    have h := (memLp_poissonCandidates_count_real μ (r i)).integrable one_le_two
    change Integrable (fun w : CandidateConfiguration X ↦ (w.1 : ℝ)) (ν i) at h
    rw [← (hEval i).map_eq] at h
    exact h.comp_measurable (hEval i).measurable
  change (∫ w : I → CandidateConfiguration X, ∑ i, ((w i).1 : ℝ) ∂P) = _
  rw [integral_finset_sum _ (fun i _ ↦ hInt i)]
  apply Finset.sum_congr rfl
  intro i _
  rw [← integral_map (hEval i).measurable.aemeasurable
    (measurable_candidateConfiguration_count_real (X := X)).aestronglyMeasurable,(hEval i).map_eq]
  exact integral_poissonCandidates_count_real μ (r i)

theorem integral_sq_schedule_poissonCandidates_count_le
    {I X : Type*} [Fintype I] [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (r : I → ℝ≥0) :
    let P := Measure.pi (fun i ↦ poissonCandidates μ (r i))
    Integrable (fun w : I → CandidateConfiguration X ↦ (∑ i, ((w i).1 : ℝ))^2) P ∧
      (∫ w : I → CandidateConfiguration X, (∑ i, ((w i).1 : ℝ))^2 ∂P) ≤
        (Fintype.card I : ℝ)*∑ i, ((r i : ℝ)^2+r i) := by
  intro P
  let ν (i : I) := poissonCandidates μ (r i)
  let C (i : I) (w : I → CandidateConfiguration X) := ((w i).1 : ℝ)
  have hEval (i : I) : MeasurePreserving (fun w : I → CandidateConfiguration X ↦ w i) P (ν i) :=
    measurePreserving_pi_probability_eval ν i
  have hInt (i : I) : Integrable (fun w ↦ C i w^2) P := by
    have h := (memLp_two_iff_integrable_sq
      (measurable_candidateConfiguration_count_real (X := X)).aestronglyMeasurable).mp
      (memLp_poissonCandidates_count_real μ (r i))
    change Integrable (fun w : CandidateConfiguration X ↦ (w.1 : ℝ)^2) (ν i) at h
    rw [← (hEval i).map_eq] at h
    exact h.comp_measurable (hEval i).measurable
  have hM (i : I) : Measurable (C i) := measurable_candidateConfiguration_count_real.comp (hEval i).measurable
  have hSqMeas : Measurable (fun w ↦ (∑ i, C i w)^2) :=
    (Finset.measurable_sum _ fun i _ ↦ hM i).pow_const _
  have hDom : Integrable (fun w ↦ (Fintype.card I : ℝ)*∑ i, C i w^2) P :=
    (integrable_finset_sum _ fun i _ ↦ hInt i).const_mul _
  have hPoint (w : I → CandidateConfiguration X) :
      (∑ i, C i w)^2 ≤ (Fintype.card I : ℝ)*∑ i, C i w^2 := by
    simpa only [Finset.card_univ] using
      sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i ↦ C i w)
  have hAll : Integrable (fun w ↦ (∑ i, C i w)^2) P :=
    hDom.mono' hSqMeas.aestronglyMeasurable
      (ae_of_all _ fun w ↦ (Real.norm_of_nonneg (sq_nonneg _)).trans_le (hPoint w))
  refine ⟨hAll,(integral_mono hAll hDom hPoint).trans_eq ?_⟩
  rw [integral_const_mul,integral_finset_sum _ (fun i _ ↦ hInt i)]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  change (∫ w : I → CandidateConfiguration X, ((w i).1 : ℝ)^2 ∂P) = _
  rw [← integral_map (hEval i).measurable.aemeasurable
    ((measurable_candidateConfiguration_count_real (X := X)).pow_const 2).aestronglyMeasurable,
    (hEval i).map_eq]
  exact integral_sq_poissonCandidates_count_real μ (r i)

end FixedMass
