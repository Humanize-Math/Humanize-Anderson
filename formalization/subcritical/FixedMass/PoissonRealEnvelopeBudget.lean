import FixedMass.PoissonRealEnvelope

/-! Tail reduction for the averaged two-contour envelope. -/

open Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace FixedMass
noncomputable section

set_option maxHeartbeats 1300000 in
theorem integral_two_contour_real_envelope_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Rare Clip Exceptional : Set Ω}
    (hRare : MeasurableSet Rare) (hClip : MeasurableSet Clip) (hEx : MeasurableSet Exceptional)
    {A C E : Ω → ℝ} (hA : Measurable A) (hC : MemLp C 2 μ) (hE : Integrable E μ)
    {L J K M : ℝ} (hL : 0 ≤ L) (hJ : 0 ≤ J) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hA₀ : ∀ p, 0 ≤ A p) (hA₁ : ∀ p, A p ≤ M) (hC₀ : ∀ p, 0 ≤ C p)
    (hCut : ∀ p ∉ Exceptional, C p ≤ K) :
    (∫ p, 2*poissonReferenceEnvelope Rare Clip A C E L J p +
      4*Clip.indicator (fun _ ↦ (1 : ℝ)) p ∂μ) ≤
      2*(1+10*L*K)*J*(∫ p, Rare.indicator A p ∂μ)+(8+4*K)*μ.real Clip+
        4*Real.exp (-10*L)*K+(4*Real.exp (-10*L)+20*L*J*M+4)*
          (Real.sqrt (μ.real Exceptional)*Real.sqrt (∫ p, C p^2 ∂μ)) +
        2*∫ p, E p ∂μ := by
  have hCI : Integrable C μ := hC.integrable one_le_two
  have hAI : Integrable A μ := (integrable_const M).mono' hA.aestronglyMeasurable
    (ae_of_all _ fun p ↦ by rw [Real.norm_of_nonneg (hA₀ p)]; exact hA₁ p)
  have hCA : Integrable (fun p ↦ C p*A p) μ :=
    (hCI.mul_const M).mono' (hC.aestronglyMeasurable.mul hA.aestronglyMeasurable) (ae_of_all _ fun p ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (hC₀ p) (hA₀ p))]
      exact mul_le_mul_of_nonneg_left (hA₁ p) (hC₀ p))
  rw [← two_contour_envelopes_add_clipping hRare hClip hAI hCI hCA hE L J,
    integral_poissonReferenceEnvelope hRare hClip hAI hCI hCA hE L J]
  have h := averaged_rare_reference_envelope_le_of_score_cutoff hRare hClip hEx hA hC
    (Real.exp_nonneg (-10*L)) hL hJ hK hM hA₀ hA₁ hC₀ hCut (E := ∫ p, E p ∂μ)
  exact (add_le_add_right (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2)) _).trans_eq (by ring)

end
end FixedMass
