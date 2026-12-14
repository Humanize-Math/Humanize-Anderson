import FixedMass.PhysicalCoupledResidualInsertion
import FixedMass.PhysicalCoupledPoissonConditioning

/-! A conditional estimate of the exact coupled insertion observable
controls the nominal physical expectation appearing in the Mecke derivative. -/

open Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ContinuousMap ENNReal FixedMass InnerProductSpace NNReal

namespace FixedMass
noncomputable section

local instance physicalCoupledNominalEnvelope_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1700000 in
theorem norm_nominalPhysicalInsertion_le_integral_rawEnvelope
    {Ω Ξ J : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} {Q : Measure Ξ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) (V : WhiteNoiseLaw (volume : Measure UnitTorus) Q)
    {ε : ℝ} (hε : 0 < ε) {r : ℝ} (hr : 0 < r)
    (A T : Set UnitTorus) (hA : MeasurableSet A) (hT : MeasurableSet T)
    (hVol : 0 < (volume : Measure UnitTorus).real T)
    {n : ℕ} (rate : Fin (n+1) → ℝ≥0) (S : Fin (n+1) → Set UnitTorus)
    (hS : ∀ i, MeasurableSet (S i)) {B : ℝ} (hB : 0 ≤ B)
    (strength counterterm m : ℝ) (hm : 0 < m) (q : Fin (n+1) → ScreeningRadius)
    {σ g : ℝ} (hσ : 0 < σ) (hg : 0 < g) (j : Finset J) (f : J → UnitTorusL2) (x : UnitTorus)
    (G : PhysicalResidualScheduleInput (n+1) → ℝ) :
    let U := pairedLocalCubeMollifiedRemainder φ W V hε r A T hA hT
    let c := pairedLocalCubeGaussianDirection r A T hA hT
    let d := φ.coordinateProfile hε (localCubeGaussianDirection r T hT)
    let P₀ := (P.prod Q).map U
    let P₁ := gaussianReal 0 ((‖c‖^2)⁻¹).toNNReal
    let ν₀ := ActivationDecisionTree.uniformMark.prod ActivationDecisionTree.uniformMark
    let ν₁ := ActivationDecisionTree.uniformMark
    let M₀ := Measure.pi fun i ↦ poissonCandidates unitTorusDoubleMarkedCentreLaw (rate i)
    let M₁ := Measure.pi fun i ↦ poissonCandidates unitTorusMarkedCentreLaw (rate i)
    let M := (P₀.prod P₁).prod (M₀.prod M₁)
    let F := physicalResidualScheduleInsertion hB strength ε counterterm m hm q σ g j f x d A S
    Integrable G M →
    (∀ (k₀ k₁ : Fin (n+1) → ℕ),
      (∏ i, poissonPMF (rate i) (k₀ i)) * (∏ i, poissonPMF (rate i) (k₁ i)) ≠ 0 →
      ∀ᵐ p ∂P₀.prod ((centreArrayLaw k₀).prod (centreArrayLaw k₁)),
        ‖∫ u, F (joinCountedSchedules k₀ k₁ (p,u))
          ∂P₁.prod ((markArrayLaw ν₀ k₀).prod (markArrayLaw ν₁ k₁))‖ ≤
        ∫ u, G (joinCountedSchedules k₀ k₁ (p,u))
          ∂P₁.prod ((markArrayLaw ν₀ k₀).prod (markArrayLaw ν₁ k₁))) →
    ‖∫ p, physicalClampedScheduleInsertion hB strength ε counterterm m hm q σ g j f x p
      ∂(P.map (φ.sample W ε)).prod M₁‖ ≤ ∫ p, G p ∂M := by
  intro U c d P₀ P₁ ν₀ ν₁ M₀ M₁ M F hG hC
  let R₀ (i : Fin (n+1)) := poissonCandidates unitTorusDoubleMarkedCentreLaw (rate i)
  let R₁ (i : Fin (n+1)) := poissonCandidates unitTorusMarkedCentreLaw (rate i)
  letI : ∀ i, IsProbabilityMeasure (R₀ i) := fun _ ↦ poissonCandidates_isProbabilityMeasure _ _
  letI : ∀ i, IsProbabilityMeasure (R₁ i) := fun _ ↦ poissonCandidates_isProbabilityMeasure _ _
  letI : IsProbabilityMeasure M₀ := Measure.pi.instIsProbabilityMeasure R₀
  letI : IsProbabilityMeasure M₁ := Measure.pi.instIsProbabilityMeasure R₁
  letI : IsProbabilityMeasure P₀ := isProbabilityMeasure_map
    (measurable_pairedLocalCubeMollifiedRemainder φ W V hε r A T hA hT).aemeasurable
  letI : IsProbabilityMeasure P₁ := inferInstanceAs (IsProbabilityMeasure (gaussianReal 0 ((‖c‖^2)⁻¹).toNNReal))
  letI : IsProbabilityMeasure M := inferInstanceAs (IsProbabilityMeasure ((P₀.prod P₁).prod (M₀.prod M₁)))
  letI : IsProbabilityMeasure ν₀ := inferInstanceAs (IsProbabilityMeasure
    (ActivationDecisionTree.uniformMark.prod ActivationDecisionTree.uniformMark))
  letI : IsProbabilityMeasure ν₁ := inferInstanceAs (IsProbabilityMeasure ActivationDecisionTree.uniformMark)
  have hFM : Measurable F :=
    measurable_physicalResidualScheduleInsertion hB strength ε counterterm m hm q σ g j f x d A S hA hS
  have hFI : Integrable F M := (integrable_const (2 : ℝ)).mono' hFM.aestronglyMeasurable
    (ae_of_all _ (norm_physicalResidualScheduleInsertion_le_two hB strength ε counterterm m hm q hσ hg j f x d A S))
  have h := norm_integral_le_of_two_poissonSchedules_fixed_centres P₀ P₁ ν₀ ν₁ rate rate F G hFI hG hC
  have hLaw := law_physicalResidualScheduleInsertion_eq_nominal φ W V hε hr A T hA hT hVol rate S hS hB
    strength counterterm m hm q σ g j f x
  have hN := measurable_physicalClampedScheduleInsertion hB strength ε counterterm m hm q σ g j f x
  let F₀ := physicalClampedScheduleInsertion hB strength ε counterterm m hm q σ g j f x
  let N := (P.map (φ.sample W ε)).prod M₁
  change M.map F = N.map F₀ at hLaw
  have hIntegral : (∫ z, id z ∂M.map F) = ∫ z, id z ∂N.map F₀ :=
    congrArg (fun μ : Measure ℂ ↦ ∫ z, id z ∂μ) hLaw
  have hId : ∀ μ : Measure ℂ, AEStronglyMeasurable (id : ℂ → ℂ) μ :=
    fun _ ↦ measurable_id.aestronglyMeasurable
  rw [integral_map hFM.aemeasurable (hId _),integral_map hN.aemeasurable (hId _)] at hIntegral
  change (∫ p, F p ∂M) = ∫ p, F₀ p ∂N at hIntegral
  change ‖∫ p, F₀ p ∂N‖ ≤ _
  rw [← hIntegral]
  exact h

end
end FixedMass
