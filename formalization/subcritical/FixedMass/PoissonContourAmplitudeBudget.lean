import FixedMass.PoissonScoreBudget

/-! Average the rare-event local resolvent bound and discard both bad
clipping configurations and the exceptional conditional score. -/

open Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

noncomputable section
namespace FixedMass

theorem integral_rare_contrast_le_reference_energy
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Rare Clip : Set Ω} (hRare : MeasurableSet Rare) (hClip : MeasurableSet Clip)
    {F A : Ω → ℝ} (hF : Measurable F) (hA : Integrable A μ)
    {B J : ℝ} (hB : 0 ≤ B) (hJ : 0 ≤ J)
    (hF₀ : ∀ p, 0 ≤ F p) (hF₁ : ∀ p, F p ≤ B) (hA₀ : ∀ p, 0 ≤ A p)
    (hGood : ∀ᵐ p ∂μ, p ∉ Clip → F p ≤ J*A p) :
    (∫ p, Rare.indicator F p ∂μ) ≤ J*(∫ p, Rare.indicator A p ∂μ)+B*μ.real Clip := by
  let U := Rare.indicator F
  let V := Rare.indicator A
  let W := Clip.indicator (fun _ : Ω ↦ B)
  have hFI : Integrable F μ := (integrable_const B).mono' hF.aestronglyMeasurable
    (ae_of_all _ fun p ↦ (Real.norm_of_nonneg (hF₀ p)).trans_le (hF₁ p))
  have hVI : Integrable V μ := hA.indicator hRare
  have hWI : Integrable W μ := (integrable_const B).indicator hClip
  have hP : ∀ᵐ p ∂μ, U p ≤ J*V p+W p := by
    filter_upwards [hGood] with p hp
    have hV₀ : 0 ≤ V p := indicator_nonneg (fun _ _ ↦ hA₀ _) p
    have hW₀ : 0 ≤ W p := indicator_nonneg (fun _ _ ↦ hB) p
    by_cases hr : p ∈ Rare
    · rw [show U p = F p from indicator_of_mem hr _,show V p = A p from indicator_of_mem hr _]
      by_cases hc : p ∈ Clip
      · rw [show W p = B from indicator_of_mem hc _]
        exact (hF₁ p).trans (le_add_of_nonneg_left (mul_nonneg hJ (hA₀ p)))
      · exact (hp hc).trans (le_add_of_nonneg_right hW₀)
    · rw [show U p = 0 from indicator_of_not_mem hr _]
      exact add_nonneg (mul_nonneg hJ hV₀) hW₀
  have h := integral_mono_ae (hFI.indicator hRare) ((hVI.const_mul J).add hWI) hP
  change (∫ p, U p ∂μ) ≤ ∫ p, J*V p+W p ∂μ at h
  rw [integral_add (hVI.const_mul J) hWI,integral_const_mul] at h
  have hMass : (∫ p, W p ∂μ) = B*μ.real Clip := by
    change (∫ p, Clip.indicator (fun _ : Ω ↦ B) p ∂μ) = _
    rw [integral_indicator hClip,integral_const,Measure.real_def]
    simp [mul_comm]
    exact Or.inl rfl
  rwa [hMass] at h

theorem integral_rare_contrast_score_le_reference_energy
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Rare Clip Exceptional : Set Ω}
    (hRare : MeasurableSet Rare) (hClip : MeasurableSet Clip) (hEx : MeasurableSet Exceptional)
    {F A C : Ω → ℝ} (hF : Measurable F) (hA : Integrable A μ) (hC : MemLp C 2 μ)
    {B J K : ℝ} (hB : 0 ≤ B) (hJ : 0 ≤ J) (hK : 0 ≤ K)
    (hF₀ : ∀ p, 0 ≤ F p) (hF₁ : ∀ p, F p ≤ B) (hA₀ : ∀ p, 0 ≤ A p) (hC₀ : ∀ p, 0 ≤ C p)
    (hGood : ∀ᵐ p ∂μ, p ∉ Clip → F p ≤ J*A p)
    (hCut : ∀ p ∉ Exceptional, C p ≤ K) :
    (∫ p, Rare.indicator F p*C p ∂μ) ≤
      K*J*(∫ p, Rare.indicator A p ∂μ)+K*B*μ.real Clip+
        B*(Real.sqrt (μ.real Exceptional)*Real.sqrt (∫ p, C p^2 ∂μ)) := by
  have hI₀ (p : Ω) : 0 ≤ Rare.indicator F p := indicator_nonneg (fun _ _ ↦ hF₀ _) p
  have hI₁ (p : Ω) : Rare.indicator F p ≤ B := by
    by_cases hp : p ∈ Rare
    · rw [indicator_of_mem hp]
      exact hF₁ p
    · rw [indicator_of_not_mem hp]
      exact hB
  have hBound := integral_bounded_observable_score_le hEx (hF.indicator hRare) hC hB hK hI₀ hI₁ hC₀ hCut
  have hAmp := integral_rare_contrast_le_reference_energy hRare hClip hF hA hB hJ hF₀ hF₁ hA₀ hGood
  refine hBound.trans ((add_le_add_right (mul_le_mul_of_nonneg_left hAmp hK) _).trans_eq ?_)
  ring

end FixedMass
