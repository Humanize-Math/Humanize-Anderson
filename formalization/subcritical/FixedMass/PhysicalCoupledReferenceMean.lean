import FixedMass.PhysicalCoupledResidualMarginals
import FixedMass.PoissonGaugeStageEstimate

/-! The averaged local reference energy uses the original global
candidate-only resolvent, with spatial dependence only in the gauge. -/

open Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ContinuousMap FixedMass NNReal

namespace FixedMass
noncomputable section

local instance physicalCoupledReferenceMean_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem localResolventEnergy_unitGaugeCube (r a : ℝ) (x : UnitTorus) (R : UnitTorusOperator) (f : UnitTorusL2) :
    let hE := measurableSet_unitGaugeCube (0 : UnitTorus) r a
    localResolventEnergy (unitGaugeCube x r a) (measurableSet_unitGaugeCube _ _ _) r R f =
      localTorusEnergy hE x (R f)+r^4*localTorusEnergy hE x f := by
  intro hE
  simp only [localResolventEnergy,localTorusEnergy,shiftedTorusRegion_unitGaugeCube]

set_option maxHeartbeats 1300000 in
theorem integrable_localTorusEnergy_of_uniform_norm
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {E : Set UnitTorus} (hE : MeasurableSet E) (x : UnitTorus) (u : Ω → UnitTorusL2) (hU : Measurable u)
    {H : ℝ} (hNorm : ∀ p, ‖u p‖^2 ≤ H) :
    Integrable (fun p ↦ localTorusEnergy hE x (u p)) P := by
  have hMap : Measurable (fun p ↦ (x,u p)) := measurable_const.prodMk hU
  have hMeas : Measurable (fun p ↦ localTorusEnergy hE x (u p)) := by
    change Measurable ((fun y : UnitTorus × UnitTorusL2 ↦ localTorusEnergy hE y.1 y.2) ∘
      fun p ↦ (x,u p))
    exact (measurable_localTorusEnergy hE).comp hMap
  apply (integrable_const H).mono' hMeas.aestronglyMeasurable
  exact ae_of_all _ fun p ↦ by
    rw [Real.norm_of_nonneg (show 0 ≤ localTorusEnergy hE x (u p) from sq_nonneg _)]
    exact (localTorusEnergy_le hE x (u p)).trans (hNorm p)

set_option maxHeartbeats 2300000 in
theorem integral_physicalResidualReferenceEnergy_eq_original
    {Ω Ξ J : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} {Q : Measure Ξ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) (V : WhiteNoiseLaw (volume : Measure UnitTorus) Q)
    {ε : ℝ} (hε : 0 < ε) {n : ℕ} (q : Fin (n+1) → ScreeningRadius)
    (A T : Set UnitTorus) (hA : MeasurableSet A) (hT : MeasurableSet T)
    (hVol : 0 < (volume : Measure UnitTorus).real T)
    (rate : Fin (n+1) → ℝ≥0)
    {B : ℝ} (hB : 0 ≤ B) (strength counterterm m : ℝ) (hm : 0 < m)
    {σ : ℝ} (hσ : 0 < σ) (j : Finset J) (f : J → UnitTorusL2)
    (a : ℝ) (x : UnitTorus) :
    let r := (q (Fin.last n)).radius
    let U := pairedLocalCubeMollifiedRemainder φ W V hε r A T hA hT
    let c := pairedLocalCubeGaussianDirection r A T hA hT
    let d := φ.coordinateProfile hε (localCubeGaussianDirection r T hT)
    let M₀ := Measure.pi fun i ↦ poissonCandidates unitTorusDoubleMarkedCentreLaw (rate i)
    let M₁ := Measure.pi fun i ↦ poissonCandidates unitTorusMarkedCentreLaw (rate i)
    let μ := (((P.prod Q).map U).prod (gaussianReal 0 ((‖c‖^2)⁻¹).toNNReal)).prod (M₀.prod M₁)
    let P₀ := (P.map (φ.sample W ε)).prod M₁
    let E := unitGaugeCube (0 : UnitTorus) r a
    let hE : MeasurableSet E := measurableSet_unitGaugeCube _ _ _
    let u (i : J) := physicalClampedScheduleReferenceVector hB strength ε counterterm m hm q σ (f i)
    (∫ p, physicalResidualReferenceEnergy hB strength ε counterterm m hm q σ j f d (unitGaugeCube x r a)
      (measurableSet_unitGaugeCube _ _ _) p ∂μ) =
      ∑ i ∈ j, ((∫ p, localTorusEnergy hE x (u i p) ∂P₀) + r^4*localTorusEnergy hE x (f i)) := by
  intro r U c d M₀ M₁ μ P₀ E hE u
  let R₁ (i : Fin (n+1)) := poissonCandidates unitTorusMarkedCentreLaw (rate i)
  letI : ∀ i, IsProbabilityMeasure (R₁ i) := fun _ ↦ poissonCandidates_isProbabilityMeasure _ _
  letI : IsProbabilityMeasure M₁ := Measure.pi.instIsProbabilityMeasure R₁
  letI : IsProbabilityMeasure (P.map (φ.sample W ε)) := isProbabilityMeasure_map (φ.measurable_sample W ε).aemeasurable
  letI : IsProbabilityMeasure P₀ := inferInstanceAs (IsProbabilityMeasure ((P.map (φ.sample W ε)).prod M₁))
  have hr : 0 < r := (q (Fin.last n)).radius_pos
  have hLaw : MeasurePreserving (physicalResidualOriginalSample d) μ P₀ :=
    measurePreserving_physicalResidualOriginalSample φ W V hε hr A T hA hT hVol rate
  let Ref (p : C(UnitTorus, ℂ) × (Fin (n+1) → UnitTorusCandidate)) :=
    ∑ i ∈ j, (localTorusEnergy hE x (u i p)+r^4*localTorusEnergy hE x (f i))
  have hU (i : J) : Measurable (u i) :=
    measurable_physicalClampedScheduleReferenceVector hB strength ε counterterm m hm q σ (f i)
  have hM : Measurable Ref := Finset.measurable_sum _ fun i _ ↦
    ((measurable_localTorusEnergy hE).comp (measurable_const.prodMk (hU i))).add measurable_const
  have hPoint (p : PhysicalResidualScheduleInput (n+1)) :
      physicalResidualReferenceEnergy hB strength ε counterterm m hm q σ j f d (unitGaugeCube x r a)
        (measurableSet_unitGaugeCube _ _ _) p = Ref (physicalResidualOriginalSample d p) :=
    Finset.sum_congr rfl fun i _ ↦ localResolventEnergy_unitGaugeCube r a x _ _
  have hPointI : (∫ p, physicalResidualReferenceEnergy hB strength ε counterterm m hm q σ j f d (unitGaugeCube x r a)
      (measurableSet_unitGaugeCube _ _ _) p ∂μ) =
      ∫ p, Ref (physicalResidualOriginalSample d p) ∂μ := integral_congr_ae (ae_of_all _ hPoint)
  rw [hPointI]
  have hEq : (∫ p, Ref (physicalResidualOriginalSample d p) ∂μ) = ∫ p, Ref p ∂P₀ := by
    rw [← hLaw.map_eq]
    exact (integral_map hLaw.measurable.aemeasurable hM.aestronglyMeasurable).symm
  rw [hEq]
  have hI (i : J) : Integrable (fun p ↦ localTorusEnergy hE x (u i p)) P₀ := by
    exact integrable_localTorusEnergy_of_uniform_norm hE x (u i) (hU i) (fun p ↦
      pow_le_pow_left₀ (norm_nonneg _) (norm_physicalClampedScheduleReferenceVector_le hB strength ε counterterm m hm q hσ (f i) p) 2)
  unfold Ref
  have hSum := integral_finset_sum j (fun i _ ↦ (hI i).add (integrable_const (r^4*localTorusEnergy hE x (f i))))
  simp only [Pi.add_apply] at hSum
  rw [hSum]
  apply Finset.sum_congr rfl
  intro i hi
  have hMass : P₀.real univ = 1 := by simp [Measure.real_def]
  have hAdd := integral_add (hI i) (integrable_const (r^4*localTorusEnergy hE x (f i)))
  simp only [Pi.add_apply] at hAdd
  rw [hAdd,integral_const,hMass,one_smul]

end
end FixedMass
