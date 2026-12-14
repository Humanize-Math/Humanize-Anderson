import FixedMass.PoissonScheduleConditioning

/-! Conditional norm comparisons can be averaged without measuring a
complex contour integral as a joint function of the random stage counts. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace FixedMass
noncomputable section

private theorem norm_integral_sum_measure_le_of_conditionals
    {K Z E : Type*} [MeasurableSpace Z] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (μ : K → Measure Z) (F : Z → E) (G : Z → ℝ)
    (hFI : Integrable F (Measure.sum μ)) (hGI : Integrable G (Measure.sum μ))
    (h : ∀ k, ‖∫ z, F z ∂μ k‖ ≤ ∫ z, G z ∂μ k) :
    ‖∫ z, F z ∂Measure.sum μ‖ ≤ ∫ z, G z ∂Measure.sum μ := by
  have hF := hasSum_integral_measure hFI
  have hG := hasSum_integral_measure hGI
  apply le_of_tendsto_of_tendsto' hF.norm hG
  intro s
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun k _ ↦ h k))

/-- Average comparisons stated conditionally on a count and an outer
configuration. Each count has its own independent conditional mark law. -/
theorem norm_integral_le_of_weighted_conditioning
    {K Z E : Type*} [MeasurableSpace Z] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (D M : K → Type*) [∀ k, MeasurableSpace (D k)]
    [∀ k, MeasurableSpace (M k)] (P : ∀ k, Measure (D k)) (Q : ∀ k, Measure (M k))
    [∀ k, IsFiniteMeasure (P k)] [∀ k, IsFiniteMeasure (Q k)]
    (a : K → ℝ≥0∞) (ha : ∀ k, a k ≠ ⊤) (J : ∀ k, D k × M k → Z)
    (hJ : ∀ k, Measurable (J k)) (μ : Measure Z)
    (hμ : μ = Measure.sum (fun k ↦ a k • ((P k).prod (Q k)).map (J k)))
    (F : Z → E) (G : Z → ℝ) (hFI : Integrable F μ) (hGI : Integrable G μ)
    (hC : ∀ k, a k ≠ 0 → ∀ᵐ d ∂P k,
      ‖∫ u, F (J k (d,u)) ∂Q k‖ ≤ ∫ u, G (J k (d,u)) ∂Q k) :
    ‖∫ z, F z ∂μ‖ ≤ ∫ z, G z ∂μ := by
  rw [hμ] at hFI hGI ⊢
  apply norm_integral_sum_measure_le_of_conditionals _ _ _ hFI hGI
  intro k
  by_cases hk : a k = 0
  · simp [hk]
  let ν := (P k).prod (Q k)
  have hFN := hFI.mono_measure (Measure.le_sum _ k)
  have hGN := hGI.mono_measure (Measure.le_sum _ k)
  have hFmap : Integrable F (ν.map (J k)) := (integrable_smul_measure hk (ha k)).mp hFN
  have hGmap : Integrable G (ν.map (J k)) := (integrable_smul_measure hk (ha k)).mp hGN
  have hFk := (integrable_map_measure hFmap.aestronglyMeasurable (hJ k).aemeasurable).mp hFmap
  have hGk := (integrable_map_measure hGmap.aestronglyMeasurable (hJ k).aemeasurable).mp hGmap
  rw [integral_smul_measure, integral_smul_measure,
    integral_map (hJ k).aemeasurable hFmap.aestronglyMeasurable,
    integral_map (hJ k).aemeasurable hGmap.aestronglyMeasurable,
    norm_smul, Real.norm_of_nonneg ENNReal.toReal_nonneg, smul_eq_mul]
  apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
  change ‖∫ x, (F ∘ J k) x ∂(P k).prod (Q k)‖ ≤ ∫ x, (G ∘ J k) x ∂(P k).prod (Q k)
  rw [integral_prod (F ∘ J k) hFk, integral_prod (G ∘ J k) hGk]
  exact norm_integral_le_of_norm_le hGk.integral_prod_left (hC k hk)

end
end FixedMass
