import FixedMass.PhysicalCoupledResidualMarginals

/-! The inserted activation rare event factors from the original
reference energy under the exact residual-coordinate experiment. -/

open Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ContinuousMap FixedMass NNReal

namespace FixedMass
noncomputable section

local instance physicalCoupledResidualFactor_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2300000 in
theorem integral_physicalResidual_rare_reference_factor
    {Ω Ξ J : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} {Q : Measure Ξ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) (V : WhiteNoiseLaw (volume : Measure UnitTorus) Q)
    {ε : ℝ} (hε : 0 < ε) {n : ℕ} (q : Fin (n+1) → ScreeningRadius)
    (A T : Set UnitTorus) (hA : MeasurableSet A) (hT : MeasurableSet T)
    (hVol : 0 < (volume : Measure UnitTorus).real T)
    (rate : Fin (n+1) → ℝ≥0) (S : Fin (n+1) → Set UnitTorus) (hS : ∀ i, MeasurableSet (S i))
    {B : ℝ} (hB : 0 ≤ B) (strength counterterm m : ℝ) (hm : 0 < m)
    {σ : ℝ} (hσ : 0 < σ) (j : Finset J) (f : J → UnitTorusL2)
    (E : Set UnitTorus) (hE : MeasurableSet E) (x : UnitTorus)
    (hWidth : 0 ≤ (q (Fin.last n)).width)
    (hReach : Metric.closedBall x ((q (Fin.last n)).width/2+
      screeningScheduleInputReach (q ∘ Fin.castSucc)+ε*φ.radius) ⊆ A) :
    let r := (q (Fin.last n)).radius
    let U := pairedLocalCubeMollifiedRemainder φ W V hε r A T hA hT
    let c := pairedLocalCubeGaussianDirection r A T hA hT
    let d := φ.coordinateProfile hε (localCubeGaussianDirection r T hT)
    let M₀ := Measure.pi fun i ↦ poissonCandidates unitTorusDoubleMarkedCentreLaw (rate i)
    let M₁ := Measure.pi fun i ↦ poissonCandidates unitTorusMarkedCentreLaw (rate i)
    let μ := (((P.prod Q).map U).prod (gaussianReal 0 ((‖c‖^2)⁻¹).toNNReal)).prod (M₀.prod M₁)
    let Rare := physicalResidualInsertedRare hB strength ε counterterm m hm q d A S x
    let Ref := physicalResidualReferenceEnergy hB strength ε counterterm m hm q σ j f d E hE
    (∫ p, Rare.indicator Ref p ∂μ) = μ.real Rare * ∫ p, Ref p ∂μ := by
  intro r U c d M₀ M₁ μ Rare Ref
  let R₀ (i : Fin (n+1)) := poissonCandidates unitTorusDoubleMarkedCentreLaw (rate i)
  let R₁ (i : Fin (n+1)) := poissonCandidates unitTorusMarkedCentreLaw (rate i)
  letI : ∀ i, IsProbabilityMeasure (R₀ i) := fun _ ↦ poissonCandidates_isProbabilityMeasure _ _
  letI : ∀ i, IsProbabilityMeasure (R₁ i) := fun _ ↦ poissonCandidates_isProbabilityMeasure _ _
  letI : IsProbabilityMeasure M₀ := Measure.pi.instIsProbabilityMeasure R₀
  letI : IsProbabilityMeasure M₁ := Measure.pi.instIsProbabilityMeasure R₁
  let raw := (P.prod Q).prod (M₀.prod M₁)
  let pull := Prod.map (fun p ↦ (U p,pairedLocalCubeCoordinate W V r A T hA hT p))
    (id : (Fin (n+1) → CandidateConfiguration (UnitTorus × (ℝ × ℝ))) × (Fin (n+1) → UnitTorusCandidate) → _)
  have hr : 0 < r := (q (Fin.last n)).radius_pos
  have hPull : MeasurePreserving pull raw μ :=
    measurePreserving_pairedLocalCubeMollifiedRemainder_coordinate_independent_data
      (M₀.prod M₁) φ W V hε hr A T hA hT hVol
  have hRare : MeasurableSet Rare := measurableSet_physicalResidualInsertedRare hB strength ε counterterm m hm q
    d A S hA hS x
  have hRef : Measurable Ref := measurable_physicalResidualReferenceEnergy hB strength ε counterterm m hm
    q σ j f d E hE
  let D := {p : (Ω × Ξ) × ((Fin (n+1) → CandidateConfiguration (UnitTorus × (ℝ × ℝ))) × (Fin (n+1) → UnitTorusCandidate)) |
    physicalClampedScheduleEnergy hB strength ε counterterm m hm (q ∘ Fin.castSucc) (q (Fin.last n)) x
      (φ.sample (regionalResampledWhiteNoise W V Aᶜ hA.compl) ε p.1,
        fun i ↦ physicalRawReplacementSchedule A S p.2 i.castSucc) < 5*(q (Fin.last n)).delta}
  let sample (p : Ω × (Fin (n+1) → CandidateConfiguration (UnitTorus × (ℝ × ℝ)))) :=
    (φ.sample W ε p.1,physicalRawOriginalSchedule p.2)
  let G (p : Ω × (Fin (n+1) → CandidateConfiguration (UnitTorus × (ℝ × ℝ)))) :=
    ∑ i ∈ j, localResolventEnergy E hE r
      (terminalShiftedInverse m hm σ (physicalClampedScheduleCandidateOnlyOperator hB strength ε counterterm m hm q
        (sample p))) (f i)
  have hG : Measurable G := by
    have hSample : Measurable sample := ((φ.measurable_sample W ε).comp measurable_fst).prodMk
      ((measurePreserving_physicalRawOriginalSchedule rate).measurable.comp measurable_snd)
    exact Finset.measurable_sum _ fun i _ ↦ measurable_localResolventEnergy_of_apply E hE r
      (fun p ↦ terminalShiftedInverse m hm σ (physicalClampedScheduleCandidateOnlyOperator hB strength ε counterterm m hm q
        (sample p))) (f i)
      ((measurable_physicalClampedScheduleReferenceVector hB strength ε counterterm m hm q σ (f i)).comp hSample)
  have hG₀ (p : Ω × (Fin (n+1) → CandidateConfiguration (UnitTorus × (ℝ × ℝ)))) : 0 ≤ G p := by
    unfold G
    exact Finset.sum_nonneg fun _ _ ↦ by unfold localResolventEnergy; positivity
  let Z (p : (Ω × Ξ) × ((Fin (n+1) → CandidateConfiguration (UnitTorus × (ℝ × ℝ))) × (Fin (n+1) → UnitTorusCandidate))) :=
    G (p.1.1,p.2.1)
  have hD : pull ⁻¹' Rare = D := by
    ext p
    change physicalClampedScheduleEnergy hB strength ε counterterm m hm (q ∘ Fin.castSucc) (q (Fin.last n)) x
      ((physicalResidualReplacementSample d A S (pull p)).1,
        fun i ↦ (physicalResidualReplacementSample d A S (pull p)).2 i.castSucc) < 5*(q (Fin.last n)).delta ↔ _
    have hR : physicalResidualReplacementSample d A S (pull p) =
        (φ.sample (regionalResampledWhiteNoise W V Aᶜ hA.compl) ε p.1,physicalRawReplacementSchedule A S p.2) :=
      (physicalResidual_samples_eq_restored_raw φ W V hε r A T hA hT S p).2
    rw [hR]
    rfl
  have hZ : Ref ∘ pull = Z := by
    funext p
    change (∑ i ∈ j, localResolventEnergy E hE r
      (terminalShiftedInverse m hm σ (physicalClampedScheduleCandidateOnlyOperator hB strength ε counterterm m hm q
        (physicalResidualOriginalSample d (pull p)))) (f i)) = _
    have hL : physicalResidualOriginalSample d (pull p) =
        (φ.sample W ε p.1.1,physicalRawOriginalSchedule p.2.1) :=
      (physicalResidual_samples_eq_restored_raw φ W V hε r A T hA hT S p).1
    rw [hL]
  have hRh : (Rare.indicator Ref) ∘ pull = D.indicator Z := by
    funext p
    have hComp : ((pull ⁻¹' Rare).indicator (Ref ∘ pull) p) = Rare.indicator Ref (pull p) :=
      indicator_comp_right pull
    rw [hD,hZ] at hComp
    exact hComp.symm
  have hMass : μ.real Rare = raw.real D := by
    rw [← hPull.map_eq,Measure.real_def,Measure.map_apply hPull.measurable hRare,hD]
    rfl
  rw [hMass,← hPull.map_eq,integral_map hPull.measurable.aemeasurable
      (hRef.indicator hRare).aestronglyMeasurable,integral_map hPull.measurable.aemeasurable hRef.aestronglyMeasurable]
  change (∫ p, ((Rare.indicator Ref) ∘ pull) p ∂raw) = raw.real D*(∫ p, (Ref ∘ pull) p ∂raw)
  rw [hRh,hZ]
  exact integral_rawReplacement_rare_mul_reference φ W V rate A S hA hS hB strength ε counterterm
    m hε hm (q ∘ Fin.castSucc) Fin.castSucc (q (Fin.last n)) x hWidth hReach G hG hG₀

set_option maxHeartbeats 2100000 in
theorem measureReal_physicalResidual_insertedRare
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} {Q : Measure Ξ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) (V : WhiteNoiseLaw (volume : Measure UnitTorus) Q)
    {ε : ℝ} (hε : 0 < ε) {n : ℕ} (q : Fin (n+1) → ScreeningRadius)
    (A T : Set UnitTorus) (hA : MeasurableSet A) (hT : MeasurableSet T)
    (hVol : 0 < (volume : Measure UnitTorus).real T)
    (rate : Fin (n+1) → ℝ≥0) (S : Fin (n+1) → Set UnitTorus) (hS : ∀ i, MeasurableSet (S i))
    {B : ℝ} (hB : 0 ≤ B) (strength counterterm m : ℝ) (hm : 0 < m)
    (x : UnitTorus) (hWidth : 0 ≤ (q (Fin.last n)).width)
    (hReach : Metric.closedBall x ((q (Fin.last n)).width/2+
      screeningScheduleInputReach (q ∘ Fin.castSucc)+ε*φ.radius) ⊆ A) :
    let r := (q (Fin.last n)).radius
    let U := pairedLocalCubeMollifiedRemainder φ W V hε r A T hA hT
    let c := pairedLocalCubeGaussianDirection r A T hA hT
    let d := φ.coordinateProfile hε (localCubeGaussianDirection r T hT)
    let M₀ := Measure.pi fun i ↦ poissonCandidates unitTorusDoubleMarkedCentreLaw (rate i)
    let M₁ := Measure.pi fun i ↦ poissonCandidates unitTorusMarkedCentreLaw (rate i)
    let μ := (((P.prod Q).map U).prod (gaussianReal 0 ((‖c‖^2)⁻¹).toNNReal)).prod (M₀.prod M₁)
    let Rare := physicalResidualInsertedRare hB strength ε counterterm m hm q d A S x
    μ.real Rare = (Q.prod M₁).real {p | physicalClampedScheduleEnergy hB strength ε counterterm m hm
      (q ∘ Fin.castSucc) (q (Fin.last n)) x (φ.sample V ε p.1,fun i ↦ p.2 i.castSucc) < 5*(q (Fin.last n)).delta} := by
  intro r U c d M₀ M₁ μ Rare
  let R₀ (i : Fin (n+1)) := poissonCandidates unitTorusDoubleMarkedCentreLaw (rate i)
  let R₁ (i : Fin (n+1)) := poissonCandidates unitTorusMarkedCentreLaw (rate i)
  letI : ∀ i, IsProbabilityMeasure (R₀ i) := fun _ ↦ poissonCandidates_isProbabilityMeasure _ _
  letI : ∀ i, IsProbabilityMeasure (R₁ i) := fun _ ↦ poissonCandidates_isProbabilityMeasure _ _
  letI : IsProbabilityMeasure M₀ := Measure.pi.instIsProbabilityMeasure R₀
  letI : IsProbabilityMeasure M₁ := Measure.pi.instIsProbabilityMeasure R₁
  let raw := (P.prod Q).prod (M₀.prod M₁)
  let pull := Prod.map (fun p ↦ (U p,pairedLocalCubeCoordinate W V r A T hA hT p))
    (id : (Fin (n+1) → CandidateConfiguration (UnitTorus × (ℝ × ℝ))) × (Fin (n+1) → UnitTorusCandidate) → _)
  have hr : 0 < r := (q (Fin.last n)).radius_pos
  have hPull : MeasurePreserving pull raw μ :=
    measurePreserving_pairedLocalCubeMollifiedRemainder_coordinate_independent_data
      (M₀.prod M₁) φ W V hε hr A T hA hT hVol
  have hRare : MeasurableSet Rare := measurableSet_physicalResidualInsertedRare hB strength ε counterterm m hm q
    d A S hA hS x
  let N (p : Ξ × (Fin (n+1) → UnitTorusCandidate)) :=
    physicalClampedScheduleEnergy hB strength ε counterterm m hm (q ∘ Fin.castSucc) (q (Fin.last n)) x
      (φ.sample V ε p.1,fun i ↦ p.2 i.castSucc)
  let N₀ (p : (Ω × Ξ) × ((Fin (n+1) → CandidateConfiguration (UnitTorus × (ℝ × ℝ))) × (Fin (n+1) → UnitTorusCandidate))) :=
    physicalClampedScheduleEnergy hB strength ε counterterm m hm (q ∘ Fin.castSucc) (q (Fin.last n)) x
      (φ.sample (regionalResampledWhiteNoise W V Aᶜ hA.compl) ε p.1,
        fun i ↦ physicalRawReplacementSchedule A S p.2 i.castSucc)
  let drop (p : (Ω × Ξ) × ((Fin (n+1) → CandidateConfiguration (UnitTorus × (ℝ × ℝ))) × (Fin (n+1) → UnitTorusCandidate))) :=
    (p.1.2,p.2.2)
  let D := {p | N₀ p < 5*(q (Fin.last n)).delta}
  let F := {p | N p < 5*(q (Fin.last n)).delta}
  have hD : pull ⁻¹' Rare = D := by
    ext p
    change physicalClampedScheduleEnergy hB strength ε counterterm m hm (q ∘ Fin.castSucc) (q (Fin.last n)) x
      ((physicalResidualReplacementSample d A S (pull p)).1,
        fun i ↦ (physicalResidualReplacementSample d A S (pull p)).2 i.castSucc) < 5*(q (Fin.last n)).delta ↔ _
    have hR : physicalResidualReplacementSample d A S (pull p) =
        (φ.sample (regionalResampledWhiteNoise W V Aᶜ hA.compl) ε p.1,physicalRawReplacementSchedule A S p.2) :=
      (physicalResidual_samples_eq_restored_raw φ W V hε r A T hA hT S p).2
    rw [hR]
    rfl
  have hN : Measurable N := (measurable_physicalClampedScheduleEnergy hB strength ε counterterm m hm
    (q ∘ Fin.castSucc) (q (Fin.last n)) x).comp
    (((φ.measurable_sample V ε).comp measurable_fst).prodMk (measurable_pi_lambda _ fun i ↦
      (measurable_pi_apply i.castSucc).comp measurable_snd))
  have hF : MeasurableSet F := measurableSet_lt hN measurable_const
  have hSwap := poissonConditioning_measurePreserving_swap_middle P M₀ Q M₁
  have hDrop : MeasurePreserving drop raw (Q.prod M₁) := by
    have hProj : MeasurePreserving (Prod.snd : (Ω × (Fin (n+1) → CandidateConfiguration (UnitTorus × (ℝ × ℝ)))) ×
      (Ξ × (Fin (n+1) → UnitTorusCandidate)) → Ξ × (Fin (n+1) → UnitTorusCandidate))
      ((P.prod M₀).prod (Q.prod M₁)) (Q.prod M₁) :=
      ⟨measurable_snd,by rw [Measure.map_snd_prod,measure_univ,one_smul]⟩
    exact hProj.comp hSwap
  have hAE : N₀ =ᵐ[raw] N ∘ drop := ae_physicalClampedScheduleEnergy_after_raw_resampling_eq_fresh
    φ W V rate A S hA hB strength ε counterterm m hε hm (q ∘ Fin.castSucc) Fin.castSucc (q (Fin.last n)) x hWidth hReach
  have hSets : D =ᵐ[raw] drop ⁻¹' F := hAE.mono fun p hp ↦ by
    change (N₀ p < 5*(q (Fin.last n)).delta) = (N (drop p) < 5*(q (Fin.last n)).delta)
    rw [show N₀ p = N (drop p) from hp]
  change μ.real Rare = (Q.prod M₁).real F
  rw [← hPull.map_eq,Measure.real_def,Measure.map_apply hPull.measurable hRare,hD,
    measure_congr hSets,← Measure.map_apply hDrop.measurable hF,hDrop.map_eq]
  rfl

end
end FixedMass
