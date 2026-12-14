import FixedMass.PhysicalCoupledRareCountMarginals
import FixedMass.PhysicalCoupledReferenceFactor
import FixedMass.PhysicalCoupledResidualScoreMoments

/-! Under the residual Gaussian and raw Poisson law the restored
original and replaced experiments retain their nominal physical laws. -/

open Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ContinuousMap FixedMass NNReal

namespace FixedMass
noncomputable section

local instance physicalCoupledResidualMarginals_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem physicalResidual_samples_eq_restored_raw
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} {Q : Measure Ξ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) (V : WhiteNoiseLaw (volume : Measure UnitTorus) Q)
    {ε : ℝ} (hε : 0 < ε) (r : ℝ) (A T : Set UnitTorus) (hA : MeasurableSet A) (hT : MeasurableSet T)
    {n : ℕ} (S : Fin n → Set UnitTorus)
    (p : (Ω × Ξ) × ((Fin n → CandidateConfiguration (UnitTorus × (ℝ × ℝ))) × (Fin n → UnitTorusCandidate))) :
    let U := pairedLocalCubeMollifiedRemainder φ W V hε r A T hA hT
    let t := pairedLocalCubeCoordinate W V r A T hA hT
    let d := φ.coordinateProfile hε (localCubeGaussianDirection r T hT)
    let u := ((U p.1,t p.1),p.2)
    physicalResidualOriginalSample d u = (φ.sample W ε p.1.1,physicalRawOriginalSchedule p.2.1) ∧
      physicalResidualReplacementSample d A S u =
        (φ.sample (regionalResampledWhiteNoise W V Aᶜ hA.compl) ε p.1,physicalRawReplacementSchedule A S p.2) := by
  intro U t d u
  have h := pairedLocalCubeMollifiedRemainder_add φ W V hε r A T hA hT p.1
  have hL : (U p.1).1+(t p.1 : ℂ) • d = φ.sample W ε p.1.1 :=
    congrArg (Prod.fst : C(UnitTorus, ℂ) × C(UnitTorus, ℂ) → C(UnitTorus, ℂ)) h
  have hR : (U p.1).2+(t p.1 : ℂ) • d =
      φ.sample (regionalResampledWhiteNoise W V Aᶜ hA.compl) ε p.1 :=
    congrArg (Prod.snd : C(UnitTorus, ℂ) × C(UnitTorus, ℂ) → C(UnitTorus, ℂ)) h
  exact ⟨Prod.ext hL rfl,Prod.ext hR rfl⟩

set_option maxHeartbeats 1500000 in
theorem measurePreserving_physicalResidualOriginalSample
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} {Q : Measure Ξ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) (V : WhiteNoiseLaw (volume : Measure UnitTorus) Q)
    {ε : ℝ} (hε : 0 < ε) {r : ℝ} (hr : 0 < r)
    (A T : Set UnitTorus) (hA : MeasurableSet A) (hT : MeasurableSet T)
    (hVol : 0 < (volume : Measure UnitTorus).real T)
    {n : ℕ} (rate : Fin n → ℝ≥0) :
    let U := pairedLocalCubeMollifiedRemainder φ W V hε r A T hA hT
    let c := pairedLocalCubeGaussianDirection r A T hA hT
    let d := φ.coordinateProfile hε (localCubeGaussianDirection r T hT)
    let M₀ := Measure.pi fun i ↦ poissonCandidates unitTorusDoubleMarkedCentreLaw (rate i)
    let M₁ := Measure.pi fun i ↦ poissonCandidates unitTorusMarkedCentreLaw (rate i)
    let μ := (((P.prod Q).map U).prod (gaussianReal 0 ((‖c‖^2)⁻¹).toNNReal)).prod (M₀.prod M₁)
    MeasurePreserving (physicalResidualOriginalSample d) μ ((P.map (φ.sample W ε)).prod M₁) := by
  intro U c d M₀ M₁ μ
  let R₀ (i : Fin n) := poissonCandidates unitTorusDoubleMarkedCentreLaw (rate i)
  let R₁ (i : Fin n) := poissonCandidates unitTorusMarkedCentreLaw (rate i)
  letI : ∀ i, IsProbabilityMeasure (R₀ i) := fun _ ↦ poissonCandidates_isProbabilityMeasure _ _
  letI : ∀ i, IsProbabilityMeasure (R₁ i) := fun _ ↦ poissonCandidates_isProbabilityMeasure _ _
  letI : IsProbabilityMeasure M₀ := Measure.pi.instIsProbabilityMeasure R₀
  letI : IsProbabilityMeasure M₁ := Measure.pi.instIsProbabilityMeasure R₁
  let raw := (P.prod Q).prod (M₀.prod M₁)
  let pull := Prod.map (fun p ↦ (U p,pairedLocalCubeCoordinate W V r A T hA hT p))
    (id : (Fin n → CandidateConfiguration (UnitTorus × (ℝ × ℝ))) × (Fin n → UnitTorusCandidate) → _)
  have hPull : MeasurePreserving pull raw μ :=
    measurePreserving_pairedLocalCubeMollifiedRemainder_coordinate_independent_data
      (M₀.prod M₁) φ W V hε hr A T hA hT hVol
  have hOrig : Measurable (physicalResidualOriginalSample (n := n) d) := measurable_physicalResidualOriginalSample d
  refine ⟨hOrig,?_⟩
  rw [← hPull.map_eq,Measure.map_map hOrig hPull.measurable]
  have hRestore : physicalResidualOriginalSample d ∘ pull =
      Prod.map (φ.sample W ε ∘ Prod.fst) (physicalRawOriginalSchedule ∘ Prod.fst) := by
    funext p
    exact (physicalResidual_samples_eq_restored_raw φ W V hε r A T hA hT (fun _ : Fin n ↦ ∅) p).1
  rw [hRestore]
  have hW := measurePreserving_physicalRawOriginalSchedule rate
  have hNoise := (φ.measurable_sample W ε).comp (measurable_fst : Measurable (Prod.fst : Ω × Ξ → Ω))
  have hSched := hW.measurable.comp
    (measurable_fst : Measurable (Prod.fst : (Fin n → CandidateConfiguration (UnitTorus × (ℝ × ℝ))) ×
      (Fin n → UnitTorusCandidate) → _))
  have hNO : (P.prod Q).map (φ.sample W ε ∘ Prod.fst) = P.map (φ.sample W ε) := by
    rw [← Measure.map_map (φ.measurable_sample W ε) measurable_fst,Measure.map_fst_prod,measure_univ,one_smul]
  have hSO : (M₀.prod M₁).map (physicalRawOriginalSchedule ∘ Prod.fst) = M₁ := by
    rw [← Measure.map_map hW.measurable measurable_fst,Measure.map_fst_prod,measure_univ,one_smul,hW.map_eq]
  change ((P.prod Q).prod (M₀.prod M₁)).map _ = _
  rw [← Measure.map_prod_map _ _ hNoise hSched,hNO,hSO]

set_option maxHeartbeats 1600000 in
theorem law_physicalResidual_rare_count_marginals
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} {Q : Measure Ξ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) (V : WhiteNoiseLaw (volume : Measure UnitTorus) Q)
    {ε : ℝ} (hε : 0 < ε) {r : ℝ} (hr : 0 < r)
    (A T : Set UnitTorus) (hA : MeasurableSet A) (hT : MeasurableSet T)
    (hVol : 0 < (volume : Measure UnitTorus).real T)
    {n : ℕ} (rate : Fin n → ℝ≥0) (S : Fin n → Set UnitTorus) (hS : ∀ i, MeasurableSet (S i))
    {B : ℝ} (hB : 0 ≤ B) (strength counterterm m : ℝ) (hm : 0 < m)
    (q : Fin n → ScreeningRadius) (E : Set UnitTorus) (hE : MeasurableSet E) :
    let U := pairedLocalCubeMollifiedRemainder φ W V hε r A T hA hT
    let c := pairedLocalCubeGaussianDirection r A T hA hT
    let d := φ.coordinateProfile hε (localCubeGaussianDirection r T hT)
    let M₀ := Measure.pi fun i ↦ poissonCandidates unitTorusDoubleMarkedCentreLaw (rate i)
    let M₁ := Measure.pi fun i ↦ poissonCandidates unitTorusMarkedCentreLaw (rate i)
    let μ := (((P.prod Q).map U).prod (gaussianReal 0 ((‖c‖^2)⁻¹).toNNReal)).prod (M₀.prod M₁)
    let F := physicalScheduleRareCandidateCount m hm
      (clampedScreeningInitial hB strength ε counterterm (id : C(UnitTorus, ℂ) → C(UnitTorus, ℂ)) measurable_id) q r E
    μ.map (F ∘ physicalResidualOriginalSample d) = ((P.map (φ.sample W ε)).prod M₁).map F ∧
    μ.map (F ∘ physicalResidualReplacementSample d A S) = ((P.map (φ.sample W ε)).prod M₁).map F := by
  intro U c d M₀ M₁ μ F
  let R₀ (i : Fin n) := poissonCandidates unitTorusDoubleMarkedCentreLaw (rate i)
  let R₁ (i : Fin n) := poissonCandidates unitTorusMarkedCentreLaw (rate i)
  letI : ∀ i, IsProbabilityMeasure (R₀ i) := fun _ ↦ poissonCandidates_isProbabilityMeasure _ _
  letI : ∀ i, IsProbabilityMeasure (R₁ i) := fun _ ↦ poissonCandidates_isProbabilityMeasure _ _
  letI : IsProbabilityMeasure M₀ := Measure.pi.instIsProbabilityMeasure R₀
  letI : IsProbabilityMeasure M₁ := Measure.pi.instIsProbabilityMeasure R₁
  let raw := (P.prod Q).prod (M₀.prod M₁)
  let pull := Prod.map (fun p ↦ (U p,pairedLocalCubeCoordinate W V r A T hA hT p))
    (id : (Fin n → CandidateConfiguration (UnitTorus × (ℝ × ℝ))) × (Fin n → UnitTorusCandidate) → _)
  have hPull : MeasurePreserving pull raw μ :=
    measurePreserving_pairedLocalCubeMollifiedRemainder_coordinate_independent_data
      (M₀.prod M₁) φ W V hε hr A T hA hT hVol
  have hFM : Measurable F := measurable_physicalScheduleRareCandidateCount m hm _ q r hE
  have hR : Measurable (F ∘ physicalResidualReplacementSample d A S) :=
    hFM.comp (measurable_physicalResidualReplacementSample d A S hA hS)
  refine ⟨?_,?_⟩
  · rw [← Measure.map_map hFM (measurable_physicalResidualOriginalSample d)]
    rw [(measurePreserving_physicalResidualOriginalSample φ W V hε hr A T hA hT hVol rate).map_eq]
  rw [← hPull.map_eq,Measure.map_map hR hPull.measurable]
  have hR' : (F ∘ physicalResidualReplacementSample d A S) ∘ pull =
      F ∘ Prod.map (φ.sample (regionalResampledWhiteNoise W V Aᶜ hA.compl) ε)
        (physicalRawReplacementSchedule A S) := by
    funext p
    exact congrArg F (physicalResidual_samples_eq_restored_raw φ W V hε r A T hA hT S p).2
  rw [hR']
  exact law_physicalScheduleRareCandidateCount_after_raw_resampling φ W V rate A S hA hS
    hB strength ε counterterm m hε hm q r E hE

end
end FixedMass
