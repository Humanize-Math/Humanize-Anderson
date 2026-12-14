import FixedMass.PhysicalCoupledWeightedInsertionMarginal
import FixedMass.PhysicalCoupledNominalEnvelope
import FixedMass.PhysicalCoupledResidualMarginals
import FixedMass.PoissonWeightedConditionalComparison

/-! Fixed-centre local comparisons also control the insertion
expectation weighted by a linear probe outside the local experiment. -/

open Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ContinuousMap FixedMass NNReal

namespace FixedMass
noncomputable section

local instance physicalCoupledWeightedNominalEnvelope_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 3200000 in
theorem norm_nominalPhysicalInsertion_retainedProbe_le_rawEnvelope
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
    (ℓ : RealTorusL2) (G : PhysicalResidualScheduleInput (n+1) → ℝ) :
    let U := pairedLocalCubeMollifiedRemainder φ W V hε r A T hA hT
    let c := pairedLocalCubeGaussianDirection r A T hA hT
    let d := φ.coordinateProfile hε (localCubeGaussianDirection r T hT)
    let ℓ₀ := whiteNoiseRegionalTest (A∪T)ᶜ (hA.union hT).compl ℓ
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
    ‖∫ p, Complex.exp ((W.evaluate ℓ₀ p.1 : ℂ)*Complex.I)*
        physicalClampedScheduleInsertion hB strength ε counterterm m hm q σ g j f x (φ.sample W ε p.1,p.2)
      ∂P.prod M₁‖ ≤ ∫ p, G p ∂M := by
  intro U c d ℓ₀ P₀ P₁ ν₀ ν₁ M₀ M₁ M F hG hC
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
  let X := (C(UnitTorus, ℂ) × C(UnitTorus, ℂ)) × ℝ
  let U' (p : Ω × Ξ) : X := (U p,W.evaluate ℓ₀ p.1)
  let P' := (P.prod Q).map U'
  let M' := (P'.prod P₁).prod (M₀.prod M₁)
  let drop (p : (X × ℝ) × ((Fin (n+1) → CandidateConfiguration (UnitTorus × (ℝ × ℝ))) × (Fin (n+1) → UnitTorusCandidate))) :
      PhysicalResidualScheduleInput (n+1) := ((p.1.1.1,p.1.2),p.2)
  let phase (p : X) := Complex.exp ((p.2 : ℂ)*Complex.I)
  have hPhase : Measurable phase := (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).measurable.comp
    measurable_snd
  have hPhaseB (p : X) : ‖phase p‖ ≤ 1 := by unfold phase; rw [Complex.norm_exp]; simp [Complex.mul_re]
  have hU' : Measurable U' := (measurable_pairedLocalCubeMollifiedRemainder φ W V hε r A T hA hT).prodMk
    ((W.measurable_evaluate ℓ₀).comp measurable_fst)
  letI : IsProbabilityMeasure P' := isProbabilityMeasure_map hU'.aemeasurable
  have hProj : MeasurePreserving (Prod.fst : X → _) P' P₀ := by
    refine ⟨measurable_fst,?_⟩
    change ((P.prod Q).map U').map Prod.fst = _
    rw [Measure.map_map measurable_fst hU']
    rfl
  have hDrop : MeasurePreserving drop M' M :=
    (hProj.prod (MeasurePreserving.id P₁)).prod (MeasurePreserving.id (M₀.prod M₁))
  have hFM : Measurable F := measurable_physicalResidualScheduleInsertion hB strength ε counterterm m hm q σ g j f x
    d A S hA hS
  have hFI : Integrable F M := (integrable_const (2 : ℝ)).mono' hFM.aestronglyMeasurable
    (ae_of_all _ (norm_physicalResidualScheduleInsertion_le_two hB strength ε counterterm m hm q hσ hg j f x d A S))
  have hFI' : Integrable (F ∘ drop) M' := (hDrop.integrable_comp hFI.aestronglyMeasurable).mpr hFI
  have hG' : Integrable (G ∘ drop) M' := (hDrop.integrable_comp hG.aestronglyMeasurable).mpr hG
  have hBound := norm_integral_weighted_le_of_two_poissonSchedules_fixed_centres P' P₁ ν₀ ν₁ rate rate
    (F ∘ drop) (G ∘ drop) phase hPhase hPhaseB hFI' hG' (fun k₀ k₁ hProb ↦ by
      let μ := (centreArrayLaw k₀).prod (centreArrayLaw k₁)
      have h := (hProj.prod (MeasurePreserving.id μ)).quasiMeasurePreserving.ae (hC k₀ k₁ hProb)
      exact h)
  have hGI : (∫ p, (G ∘ drop) p ∂M') = ∫ p, G p ∂M := by
    rw [← hDrop.map_eq]
    exact (integral_map hDrop.measurable.aemeasurable (hDrop.map_eq.symm ▸ hG.aestronglyMeasurable)).symm
  change ‖∫ p, phase p.1.1 * (F ∘ drop) p ∂M'‖ ≤ ∫ p, (G ∘ drop) p ∂M' at hBound
  rw [hGI] at hBound
  let pull := Prod.map (fun p ↦ (U' p,pairedLocalCubeCoordinate W V r A T hA hT p))
    (id : (Fin (n+1) → CandidateConfiguration (UnitTorus × (ℝ × ℝ))) × (Fin (n+1) → UnitTorusCandidate) → _)
  let raw := (P.prod Q).prod (M₀.prod M₁)
  have hPull : MeasurePreserving pull raw M' :=
    measurePreserving_pairedLocalCube_retained_probe_independent_data (M₀.prod M₁) φ W V hε hr A T hA hT hVol ℓ
  let F' (p : (X × ℝ) × ((Fin (n+1) → CandidateConfiguration (UnitTorus × (ℝ × ℝ))) × (Fin (n+1) → UnitTorusCandidate))) :=
    phase p.1.1 * F (drop p)
  have hFM' : Measurable F' := (hPhase.comp measurable_fst.fst).mul (hFM.comp hDrop.measurable)
  let N := P.prod M₁
  let F₀ (p : Ω × (Fin (n+1) → UnitTorusCandidate)) :=
    Complex.exp ((W.evaluate ℓ₀ p.1 : ℂ)*Complex.I) *
      physicalClampedScheduleInsertion hB strength ε counterterm m hm q σ g j f x (φ.sample W ε p.1,p.2)
  have hLawRaw : raw.map (F' ∘ pull) = N.map F₀ := by
    have hLaw := law_physicalClampedScheduleInsertion_weighted_after_raw_resampling φ W V hε rate A T hA hT
      S hS ℓ hB strength counterterm m hm q σ g j f x
    have hEq : F' ∘ pull = fun p ↦
        Complex.exp ((W.evaluate ℓ₀ p.1.1 : ℂ)*Complex.I) *
          physicalClampedScheduleInsertion hB strength ε counterterm m hm q σ g j f x
            (φ.sample (regionalResampledWhiteNoise W V Aᶜ hA.compl) ε p.1,physicalRawReplacementSchedule A S p.2) := by
      funext p
      have hR : physicalResidualReplacementSample d A S (drop (pull p)) =
          (φ.sample (regionalResampledWhiteNoise W V Aᶜ hA.compl) ε p.1,physicalRawReplacementSchedule A S p.2) :=
        (physicalResidual_samples_eq_restored_raw φ W V hε r A T hA hT S p).2
      change phase (U' p.1)*physicalClampedScheduleInsertion hB strength ε counterterm m hm q σ g j f x
        (physicalResidualReplacementSample d A S (drop (pull p))) = _
      rw [hR]
    rw [hEq]
    exact hLaw
  have hLaw : M'.map F' = N.map F₀ := by
    rw [← hPull.map_eq,Measure.map_map hFM' hPull.measurable]
    exact hLawRaw
  have hFM₀ : Measurable F₀ :=
    ((Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).measurable.comp
      ((W.measurable_evaluate ℓ₀).comp measurable_fst)).mul
      ((measurable_physicalClampedScheduleInsertion hB strength ε counterterm m hm q σ g j f x).comp
        (((φ.measurable_sample W ε).comp measurable_fst).prodMk measurable_snd))
  have hIntegral := congrArg (fun μ : Measure ℂ ↦ ∫ z, id z ∂μ) hLaw
  change (∫ z, id z ∂(M'.map F')) = ∫ z, id z ∂(N.map F₀) at hIntegral
  rw [integral_map hFM'.aemeasurable measurable_id.aestronglyMeasurable,
    integral_map hFM₀.aemeasurable measurable_id.aestronglyMeasurable] at hIntegral
  change (∫ p, F' p ∂M') = ∫ p, F₀ p ∂N at hIntegral
  change ‖∫ p, F₀ p ∂N‖ ≤ _
  rw [← hIntegral]
  exact hBound

end
end FixedMass
