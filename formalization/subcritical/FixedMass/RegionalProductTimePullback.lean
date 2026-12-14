import FixedMass.RegionalProductTimeIntegral
import FixedMass.RegionalScreeningObservableMoments

/-! Transporting conditional time averages to the original sample
with the same mean and all its absolute-moment bounds. -/

open Filter Function MeasureTheory ProbabilityTheory Set

noncomputable section
namespace FixedMass

set_option maxHeartbeats 850000 in
theorem regionalProductTimeAverage_pullback_error_and_moments
    {Ω T A B : Type*} [MeasurableSpace Ω] [MeasurableSpace T] [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {σ : Measure T} [IsFiniteMeasure σ]
    {I : Ω → A} {O : Ω → B} (hI : Measurable I) (hO : Measurable O) (hInd : IndepFun I O μ)
    (F : Ω × T → ℝ) (F' : (A × B) × T → ℝ) (hF' : Measurable F')
    (hEq : ∀ᵐ p ∂μ, ∀ t : T, F (p,t) = F' ((I p,O p),t))
    (hInt : Integrable F (μ.prod σ)) {d : ℝ}
    (hOsc : ∀ᵐ t ∂σ, ∀ᵐ x ∂μ.map I, ∀ᵐ y ∂μ.map O, ∀ᵐ y' ∂μ.map O,
      |F' ((x,y),t)-F' ((x,y'),t)| ≤ d) :
    let G (p : Ω) := ∫ t, F (p,t) ∂σ
    let G' (p : A × B) := ∫ t, F' (p,t) ∂σ
    let H := regionalProductAverage (μ.map O) G' ∘ I
    Measurable H ∧ (∫ p, H p ∂μ) = (∫ p, G p ∂μ) ∧ (∀ᵐ p ∂μ, |G p-H p| ≤ d*σ.real univ) ∧
      ∀ k : ℕ, Integrable (fun p ↦ |G p|^k) μ →
        Integrable (fun p ↦ |H p|^k) μ ∧ (∫ p, |H p|^k ∂μ) ≤ ∫ p, |G p|^k ∂μ := by
  intro G G' H
  let μ₀ := μ.map I
  let μ₁ := μ.map O
  letI : IsProbabilityMeasure μ₀ := isProbabilityMeasure_map hI.aemeasurable
  letI : IsProbabilityMeasure μ₁ := isProbabilityMeasure_map hO.aemeasurable
  let J := fun p ↦ (I p,O p)
  have hJ : Measurable J := hI.prodMk hO
  have hLaw : μ.map J = μ₀.prod μ₁ :=
    (indepFun_iff_map_prod_eq_prod_map_map hI.aemeasurable hO.aemeasurable).mp hInd
  let Ξ (p : Ω × T) := (J p.1,p.2)
  have hΞ : Measurable Ξ := hJ.prodMap measurable_id
  have hMap : (μ.prod σ).map Ξ = (μ₀.prod μ₁).prod σ := by
    change (μ.prod σ).map (Prod.map J id) = _
    rw [← Measure.map_prod_map _ _ hJ measurable_id,Measure.map_id,hLaw]
  have hEqAll : F =ᵐ[μ.prod σ] F' ∘ Ξ := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hEq] with p hp
    exact hp p.2
  have hInt' : Integrable F' ((μ₀.prod μ₁).prod σ) := by
    rw [← hMap,integrable_map_measure hF'.aestronglyMeasurable hΞ.aemeasurable]
    exact hInt.congr hEqAll
  have hG' : Measurable G' := hF'.stronglyMeasurable.integral_prod_right'.measurable
  have hEqG : G =ᵐ[μ] fun p ↦ G' (I p,O p) := by
    filter_upwards [hEq] with p hp
    exact integral_congr_ae (ae_of_all _ hp)
  have hErr := ae_abs_timeIntegral_sub_regionalProductAverage_le F' hF' hInt' hOsc
  obtain ⟨hMeas,hCond,hError⟩ := regionalProductAverage_pullback hI hO hInd hG' hEqG hInt'.integral_prod_left hErr
  refine ⟨hMeas,?_,hError,fun k hM ↦
    regionalProductAverage_pullback_abs_pow_le hI hO hInd hG' hEqG hInt.integral_prod_left hM⟩
  simpa only [preimage_univ,Measure.restrict_univ] using hCond univ MeasurableSet.univ

end FixedMass
