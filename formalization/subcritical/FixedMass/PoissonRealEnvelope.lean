import FixedMass.PoissonConditionalAmplitudeCutoff

/-! The real envelope used to average the local contour estimates is a
measurable scalar observable of the original experiment. -/

open Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace FixedMass
noncomputable section

def poissonReferenceEnvelope {Ω : Type*} (Rare Clip : Set Ω)
    (A C E : Ω → ℝ) (L J : ℝ) (p : Ω) : ℝ :=
  J*Rare.indicator A p + 2*Clip.indicator (fun _ ↦ (1 : ℝ)) p +
    Real.exp (-10*L)*(2*Rare.indicator C p) +
    10*L*J*Rare.indicator (fun u ↦ C u*A u) p +
    2*Clip.indicator (Rare.indicator C) p + E p

theorem poissonReferenceEnvelope_comp {Ω Ξ : Type*} (T : Ω → Ξ) (Rare Clip : Set Ξ)
    (A C E : Ξ → ℝ) (L J : ℝ) (p : Ω) :
    poissonReferenceEnvelope Rare Clip A C E L J (T p) =
      poissonReferenceEnvelope (T ⁻¹' Rare) (T ⁻¹' Clip) (A ∘ T) (C ∘ T) (E ∘ T) L J p := by
  have h (S : Set Ξ) (F : Ξ → ℝ) :
      S.indicator F (T p) = (T ⁻¹' S).indicator (F ∘ T) p := by
    by_cases hS : T p ∈ S
    · rw [indicator_of_mem hS,indicator_of_mem (show p ∈ T ⁻¹' S from hS)]
      rfl
    · rw [indicator_of_not_mem hS,indicator_of_not_mem (show p ∉ T ⁻¹' S from hS)]
  have hNested : Rare.indicator C ∘ T = (T ⁻¹' Rare).indicator (C ∘ T) := by
    funext u
    change Rare.indicator C (T u) = _
    by_cases hS : T u ∈ Rare
    · rw [indicator_of_mem hS,indicator_of_mem (show u ∈ T ⁻¹' Rare from hS)]
      rfl
    · rw [indicator_of_not_mem hS,indicator_of_not_mem (show u ∉ T ⁻¹' Rare from hS)]
  unfold poissonReferenceEnvelope
  rw [h Rare A,h Clip (fun _ ↦ 1),h Rare C,h Rare (fun u ↦ C u*A u),h Clip (Rare.indicator C),hNested]
  rfl

theorem poissonReferenceEnvelope_le_of_score_error {Ω : Type*} (Rare Clip : Set Ω)
    {A C C' E E' : Ω → ℝ} {L J : ℝ} (hL : 0 ≤ L) (hJ : 0 ≤ J)
    (p : Ω) (hA : 0 ≤ A p) (hC : C p ≤ C' p) (hE : E p ≤ E' p) :
    poissonReferenceEnvelope Rare Clip A C E L J p ≤
      poissonReferenceEnvelope Rare Clip A C' E' L J p := by
  have hRare : Rare.indicator C p ≤ Rare.indicator C' p := indicator_le_indicator hC
  have hCA : Rare.indicator (fun p ↦ C p*A p) p ≤ Rare.indicator (fun p ↦ C' p*A p) p :=
    indicator_le_indicator (mul_le_mul_of_nonneg_right hC hA)
  have hClip : Clip.indicator (Rare.indicator C) p ≤ Clip.indicator (Rare.indicator C') p :=
    indicator_le_indicator hRare
  unfold poissonReferenceEnvelope
  gcongr

theorem poissonReferenceEnvelope_mono_score_error {Ω : Type*} (Rare Clip : Set Ω)
    {A C C' E E' : Ω → ℝ} {L J : ℝ} (hL : 0 ≤ L) (hJ : 0 ≤ J)
    (hA : ∀ p, 0 ≤ A p) (hC : C ≤ C') (hE : E ≤ E') (p : Ω) :
    poissonReferenceEnvelope Rare Clip A C E L J p ≤
      poissonReferenceEnvelope Rare Clip A C' E' L J p :=
  poissonReferenceEnvelope_le_of_score_error Rare Clip hL hJ p (hA p) (hC p) (hE p)

theorem integrable_poissonReferenceEnvelope
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {Rare Clip : Set Ω} (hRare : MeasurableSet Rare) (hClip : MeasurableSet Clip)
    {A C E : Ω → ℝ} (hA : Integrable A μ) (hC : Integrable C μ)
    (hCA : Integrable (fun p ↦ C p*A p) μ) (hE : Integrable E μ) (L J : ℝ) :
    Integrable (poissonReferenceEnvelope Rare Clip A C E L J) μ := by
  have h₀ := (hA.indicator hRare).const_mul J
  have h₁ := ((integrable_const (μ := μ) (1 : ℝ)).indicator hClip).const_mul 2
  have h₂ := ((hC.indicator hRare).const_mul (2 : ℝ)).const_mul (Real.exp (-10*L))
  have h₃ := (hCA.indicator hRare).const_mul (10*L*J)
  have h₄ := ((hC.indicator hRare).indicator hClip).const_mul (2 : ℝ)
  exact ((((h₀.add h₁).add h₂).add h₃).add h₄).add hE

theorem integral_poissonReferenceEnvelope
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {Rare Clip : Set Ω} (hRare : MeasurableSet Rare) (hClip : MeasurableSet Clip)
    {A C E : Ω → ℝ} (hA : Integrable A μ) (hC : Integrable C μ)
    (hCA : Integrable (fun p ↦ C p*A p) μ) (hE : Integrable E μ) (L J : ℝ) :
    (∫ p, poissonReferenceEnvelope Rare Clip A C E L J p ∂μ) =
      J*(∫ p, Rare.indicator A p ∂μ)+2*μ.real Clip+
      Real.exp (-10*L)*(2*∫ p, Rare.indicator C p ∂μ) +
      10*L*J*(∫ p, Rare.indicator (fun u ↦ C u*A u) p ∂μ) +
      2*(∫ p, Clip.indicator (Rare.indicator C) p ∂μ) + ∫ p, E p ∂μ := by
  have h₀ := (hA.indicator hRare).const_mul J
  have h₁ := ((integrable_const (μ := μ) (1 : ℝ)).indicator hClip).const_mul 2
  have h₂ := ((hC.indicator hRare).const_mul (2 : ℝ)).const_mul (Real.exp (-10*L))
  have h₃ := (hCA.indicator hRare).const_mul (10*L*J)
  have h₄ := ((hC.indicator hRare).indicator hClip).const_mul (2 : ℝ)
  have hSum₁ := integral_add h₀ h₁
  have hSum₂ := integral_add (h₀.add h₁) h₂
  have hSum₃ := integral_add ((h₀.add h₁).add h₂) h₃
  have hSum₄ := integral_add (((h₀.add h₁).add h₂).add h₃) h₄
  have hSum₅ := integral_add ((((h₀.add h₁).add h₂).add h₃).add h₄) hE
  simp only [Pi.add_apply] at hSum₁ hSum₂ hSum₃ hSum₄ hSum₅
  unfold poissonReferenceEnvelope
  rw [hSum₅,hSum₄,hSum₃,hSum₂,hSum₁]
  have hMass : (∫ p, Clip.indicator (fun _ : Ω ↦ (1 : ℝ)) p ∂μ) = μ.real Clip :=
    integral_indicator_one hClip
  simp only [integral_const_mul,hMass]

theorem two_contour_envelopes_add_clipping
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {Rare Clip : Set Ω} (hRare : MeasurableSet Rare) (hClip : MeasurableSet Clip)
    {A C E : Ω → ℝ} (hA : Integrable A μ) (hC : Integrable C μ)
    (hCA : Integrable (fun p ↦ C p*A p) μ) (hE : Integrable E μ) (L J : ℝ) :
    2*(∫ p, poissonReferenceEnvelope Rare Clip A C E L J p ∂μ) + 4*μ.real Clip =
    ∫ p, 2*poissonReferenceEnvelope Rare Clip A C E L J p + 4*Clip.indicator (fun _ ↦ (1 : ℝ)) p ∂μ := by
  have hEnv := integrable_poissonReferenceEnvelope hRare hClip hA hC hCA hE L J
  have hInd := (integrable_const (μ := μ) (1 : ℝ)).indicator hClip
  have hMass : (∫ p, Clip.indicator (fun _ : Ω ↦ (1 : ℝ)) p ∂μ) = μ.real Clip :=
    integral_indicator_one hClip
  rw [integral_add (hEnv.const_mul 2) (hInd.const_mul 4),integral_const_mul,integral_const_mul,hMass]

end
end FixedMass
