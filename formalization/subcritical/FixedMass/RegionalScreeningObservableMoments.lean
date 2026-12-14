import FixedMass.RegionalScreeningObservable
import FixedMass.RegionalProductAverageMoments

/-! Pull back the full conditional moment estimate from the genuine
independent regional product law to the same screening sample. -/

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

noncomputable section
namespace FixedMass

set_option maxHeartbeats 850000 in
theorem regionalProductAverage_pullback_abs_pow_le
    {Ω A B : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {I : Ω → A} {O : Ω → B}
    (hI : Measurable I) (hO : Measurable O) (hInd : IndepFun I O μ)
    {F : A × B → ℝ} (hF : Measurable F) {H : Ω → ℝ}
    (hEq : H =ᵐ[μ] fun p ↦ F (I p,O p))
    (hInt : Integrable H μ) {n : ℕ} (hPow : Integrable (fun p ↦ |H p|^n) μ) :
    let G := regionalProductAverage (μ.map O) F ∘ I
    Integrable (fun p ↦ |G p|^n) μ ∧ (∫ p, |G p|^n ∂μ) ≤ ∫ p, |H p|^n ∂μ := by
  intro G
  letI : IsProbabilityMeasure (μ.map I) := isProbabilityMeasure_map hI.aemeasurable
  letI : IsProbabilityMeasure (μ.map O) := isProbabilityMeasure_map hO.aemeasurable
  let J := fun p ↦ (I p,O p)
  have hJ : Measurable J := hI.prodMk hO
  have hLaw : μ.map J = (μ.map I).prod (μ.map O) :=
    (indepFun_iff_map_prod_eq_prod_map_map hI.aemeasurable hO.aemeasurable).mp hInd
  have hIF : Integrable F ((μ.map I).prod (μ.map O)) := by
    rw [← hLaw,integrable_map_measure hF.aestronglyMeasurable hJ.aemeasurable]
    exact hInt.congr hEq
  have hFn : Measurable (fun p ↦ |F p|^n) := hF.abs.pow_const n
  have hPF : Integrable (fun p ↦ |F p|^n) ((μ.map I).prod (μ.map O)) := by
    rw [← hLaw,integrable_map_measure hFn.aestronglyMeasurable hJ.aemeasurable]
    exact hPow.congr (hEq.mono fun _ h ↦ congrArg (fun x : ℝ ↦ |x|^n) h)
  obtain ⟨hGI,hLe⟩ := integral_abs_regionalProductAverage_pow_le F hF hIF hPF
  let A (x : A) := |regionalProductAverage (μ.map O) F x|^n
  have hAm : Measurable A := (measurable_regionalProductAverage (ν := μ.map O) F hF).abs.pow_const n
  refine ⟨(integrable_map_measure hAm.aestronglyMeasurable hI.aemeasurable).1 hGI,?_⟩
  change (∫ p, A (I p) ∂μ) ≤ _
  rw [← integral_map hI.aemeasurable hAm.aestronglyMeasurable]
  refine hLe.trans_eq ?_
  rw [← hLaw,integral_map hJ.aemeasurable hFn.aestronglyMeasurable]
  exact integral_congr_ae (hEq.symm.mono fun _ h ↦ congrArg (fun x : ℝ ↦ |x|^n) h)

end FixedMass
