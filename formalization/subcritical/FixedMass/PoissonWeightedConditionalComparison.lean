import FixedMass.PoissonPairConditioning

/-! A bounded factor measurable with respect to the residual data can
be retained while averaging a fixed-centre phase comparison. -/

open Function MeasureTheory PAM4D ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace FixedMass
noncomputable section

local instance poissonWeightedConditionalComparison_unitVolume : IsProbabilityMeasure (volume : Measure UnitTorus) where
  measure_univ := by rw [torusVolume4]; norm_num

theorem norm_integral_weighted_le_of_two_poissonSchedules_fixed_centres
    {X Y U V : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace V]
    (P : Measure X) (Q : Measure Y) (ν₀ : Measure U) (ν₁ : Measure V)
    [IsFiniteMeasure P] [IsFiniteMeasure Q] [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ν₁]
    {n₀ n₁ : ℕ} (r₀ : Fin n₀ → ℝ≥0) (r₁ : Fin n₁ → ℝ≥0)
    (F : (X × Y) × ((Fin n₀ → CandidateConfiguration (UnitTorus × U)) ×
      (Fin n₁ → CandidateConfiguration (UnitTorus × V))) → ℂ)
    (G : (X × Y) × ((Fin n₀ → CandidateConfiguration (UnitTorus × U)) ×
      (Fin n₁ → CandidateConfiguration (UnitTorus × V))) → ℝ)
    (W : X → ℂ) (hW : Measurable W) (hWB : ∀ x, ‖W x‖ ≤ 1) :
    let M₀ := Measure.pi fun i ↦ poissonCandidates ((volume : Measure UnitTorus).prod ν₀) (r₀ i)
    let M₁ := Measure.pi fun i ↦ poissonCandidates ((volume : Measure UnitTorus).prod ν₁) (r₁ i)
    let μ := (P.prod Q).prod (M₀.prod M₁)
    Integrable F μ → Integrable G μ →
    (∀ (k₀ : Fin n₀ → ℕ) (k₁ : Fin n₁ → ℕ),
      (∏ i, poissonPMF (r₀ i) (k₀ i)) * (∏ i, poissonPMF (r₁ i) (k₁ i)) ≠ 0 →
      ∀ᵐ p ∂P.prod ((centreArrayLaw k₀).prod (centreArrayLaw k₁)),
        ‖∫ u, F (joinCountedSchedules k₀ k₁ (p,u))
          ∂Q.prod ((markArrayLaw ν₀ k₀).prod (markArrayLaw ν₁ k₁))‖ ≤
        ∫ u, G (joinCountedSchedules k₀ k₁ (p,u)) ∂Q.prod ((markArrayLaw ν₀ k₀).prod (markArrayLaw ν₁ k₁))) →
    ‖∫ p, W p.1.1 * F p ∂μ‖ ≤ ∫ p, G p ∂μ := by
  intro M₀ M₁ μ hF hG hC
  let F' (p : (X × Y) × ((Fin n₀ → CandidateConfiguration (UnitTorus × U)) ×
      (Fin n₁ → CandidateConfiguration (UnitTorus × V)))) := W p.1.1 * F p
  have hW' : Measurable (fun p : (X × Y) × ((Fin n₀ → CandidateConfiguration (UnitTorus × U)) ×
      (Fin n₁ → CandidateConfiguration (UnitTorus × V))) ↦ W p.1.1) :=
    hW.comp measurable_fst.fst
  have hF' : Integrable F' μ := hF.norm.mono' (hW'.aestronglyMeasurable.mul hF.aestronglyMeasurable)
    (ae_of_all _ fun p ↦ by
      change ‖W p.1.1*F p‖ ≤ ‖F p‖
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hWB _))
  apply norm_integral_le_of_two_poissonSchedules_fixed_centres P Q ν₀ ν₁ r₀ r₁ F' G hF' hG
  intro k₀ k₁ hProb
  refine (hC k₀ k₁ hProb).mono ?_
  intro p hp
  change ‖∫ u, W p.1 * F (joinCountedSchedules k₀ k₁ (p,u))
    ∂Q.prod ((markArrayLaw ν₀ k₀).prod (markArrayLaw ν₁ k₁))‖ ≤ _
  rw [integral_const_mul,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hWB p.1)).trans hp

end
end FixedMass
