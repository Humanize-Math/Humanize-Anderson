import FixedMass.PhysicalCoupledResidualMarginals
import FixedMass.PhysicalCoupledClippingTail

/-! The two-field clipping event in the conditional experiment has
exactly the same probability as the two genuine raw clipped fields. -/

open Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ContinuousMap FixedMass NNReal

namespace FixedMass
noncomputable section

local instance physicalCoupledResidualClipping_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1300000 in
theorem measureReal_physicalResidualClipped_eq_raw
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} {Q : Measure Ξ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) (V : WhiteNoiseLaw (volume : Measure UnitTorus) Q)
    {ε : ℝ} (hε : 0 < ε) {r : ℝ} (hr : 0 < r)
    (A T : Set UnitTorus) (hA : MeasurableSet A) (hT : MeasurableSet T)
    (hVol : 0 < (volume : Measure UnitTorus).real T)
    {n : ℕ} (rate : Fin n → ℝ≥0) (S : Fin n → Set UnitTorus) (hS : ∀ i, MeasurableSet (S i))
    {B : ℝ} (hB : 0 ≤ B) (strength : ℝ) :
    let U := pairedLocalCubeMollifiedRemainder φ W V hε r A T hA hT
    let c := pairedLocalCubeGaussianDirection r A T hA hT
    let d := φ.coordinateProfile hε (localCubeGaussianDirection r T hT)
    let M₀ := Measure.pi fun i ↦ poissonCandidates unitTorusDoubleMarkedCentreLaw (rate i)
    let M₁ := Measure.pi fun i ↦ poissonCandidates unitTorusMarkedCentreLaw (rate i)
    let μ := (((P.prod Q).map U).prod (gaussianReal 0 ((‖c‖^2)⁻¹).toNNReal)).prod (M₀.prod M₁)
    let ξ (p : (Ω × Ξ) × ((Fin n → CandidateConfiguration (UnitTorus × (ℝ × ℝ))) × (Fin n → UnitTorusCandidate))) :=
      φ.sample W ε p.1.1
    let ζ (p : (Ω × Ξ) × ((Fin n → CandidateConfiguration (UnitTorus × (ℝ × ℝ))) × (Fin n → UnitTorusCandidate))) :=
      φ.sample (regionalResampledWhiteNoise W V Aᶜ hA.compl) ε p.1
    μ.real (physicalResidualClipped B strength ε d A S) =
      ((P.prod Q).prod (M₀.prod M₁)).real {p |
        clampedPotential B strength ε (ξ p) ≠ rawPotential strength ε (ξ p) ∨
        clampedPotential B strength ε (ζ p) ≠ rawPotential strength ε (ζ p)} := by
  intro U c d M₀ M₁ μ ξ ζ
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
  have hClip := measurableSet_physicalResidualClipped hB strength ε d A S hA hS
  rw [← hPull.map_eq,Measure.real_def,Measure.map_apply hPull.measurable hClip]
  congr 2
  ext p
  have hL : physicalResidualOriginalSample d (pull p) = (ξ p,physicalRawOriginalSchedule p.2.1) :=
    (physicalResidual_samples_eq_restored_raw φ W V hε r A T hA hT S p).1
  have hR : physicalResidualReplacementSample d A S (pull p) = (ζ p,physicalRawReplacementSchedule A S p.2) :=
    (physicalResidual_samples_eq_restored_raw φ W V hε r A T hA hT S p).2
  change clampedPotential B strength ε (physicalResidualOriginalSample d (pull p)).1 ≠
        rawPotential strength ε (physicalResidualOriginalSample d (pull p)).1 ∨
      clampedPotential B strength ε (physicalResidualReplacementSample d A S (pull p)).1 ≠
        rawPotential strength ε (physicalResidualReplacementSample d A S (pull p)).1 ↔ _
  rw [hL,hR]
  rfl

end
end FixedMass
