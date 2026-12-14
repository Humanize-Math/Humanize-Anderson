import FixedMass.PhysicalCoupledInsertionMarginal
import FixedMass.PhysicalPairedGaussianMarksLaw

/-! The bounded insertion observable on residual fields, a real Gaussian
coordinate and raw Poisson schedules has the nominal physical law. -/

open Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ContinuousMap FixedMass InnerProductSpace NNReal

namespace FixedMass
noncomputable section

local instance physicalCoupledResidualInsertion_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

abbrev PhysicalResidualScheduleInput (n : ℕ) :=
  ((C(UnitTorus, ℂ) × C(UnitTorus, ℂ)) × ℝ) ×
      ((Fin n → CandidateConfiguration (UnitTorus × (ℝ × ℝ))) × (Fin n → UnitTorusCandidate))

def physicalResidualScheduleInsertion {J : Type*} {n : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (strength ε counterterm m : ℝ) (hm : 0 < m) (q : Fin (n+1) → ScreeningRadius)
    (σ g : ℝ) (s : Finset J) (f : J → UnitTorusL2) (x : UnitTorus)
    (d : C(UnitTorus, ℂ)) (A : Set UnitTorus) (S : Fin (n+1) → Set UnitTorus)
    (p : PhysicalResidualScheduleInput (n+1)) : ℂ :=
  physicalClampedScheduleInsertion hB strength ε counterterm m hm q σ g s f x
    (p.1.1.2+(p.1.2 : ℂ) • d,physicalRawReplacementSchedule A S p.2)

theorem measurable_physicalResidualScheduleInsertion {J : Type*} {n : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (strength ε counterterm m : ℝ) (hm : 0 < m) (q : Fin (n+1) → ScreeningRadius)
    (σ g : ℝ) (s : Finset J) (f : J → UnitTorusL2) (x : UnitTorus)
    (d : C(UnitTorus, ℂ)) (A : Set UnitTorus) (S : Fin (n+1) → Set UnitTorus)
    (hA : MeasurableSet A) (hS : ∀ i, MeasurableSet (S i)) :
    Measurable (physicalResidualScheduleInsertion hB strength ε counterterm m hm q σ g s f x d A S) := by
  have hD : Measurable (fun p : PhysicalResidualScheduleInput (n+1) ↦ (p.1.2 : ℂ) • d) :=
    (Complex.continuous_ofReal.measurable.comp measurable_fst.snd).smul measurable_const
  exact (measurable_physicalClampedScheduleInsertion hB strength ε counterterm m hm q σ g s f x).comp
    ((measurable_fst.fst.snd.add hD).prodMk ((measurable_physicalRawReplacementSchedule A S hA hS).comp measurable_snd))

theorem norm_physicalResidualScheduleInsertion_le_two
    {J : Type*} {n : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (strength ε counterterm m : ℝ) (hm : 0 < m) (q : Fin (n+1) → ScreeningRadius)
    {σ g : ℝ} (hσ : 0 < σ) (hg : 0 < g) (s : Finset J) (f : J → UnitTorusL2) (x : UnitTorus)
    (d : C(UnitTorus, ℂ)) (A : Set UnitTorus) (S : Fin (n+1) → Set UnitTorus)
    (p : PhysicalResidualScheduleInput (n+1)) :
    ‖physicalResidualScheduleInsertion hB strength ε counterterm m hm q σ g s f x d A S p‖ ≤ 2 :=
  norm_physicalCandidateOnlyInsertionObservable_le_two m hm (q (Fin.last n)) _ hσ hg s f _

set_option maxHeartbeats 1300000 in
theorem law_physicalResidualScheduleInsertion_eq_nominal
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
    (σ g : ℝ) (j : Finset J) (f : J → UnitTorusL2) (x : UnitTorus) :
    let U := pairedLocalCubeMollifiedRemainder φ W V hε r A T hA hT
    let c := pairedLocalCubeGaussianDirection r A T hA hT
    let d := φ.coordinateProfile hε (localCubeGaussianDirection r T hT)
    let M₀ := Measure.pi fun i ↦ poissonCandidates unitTorusDoubleMarkedCentreLaw (rate i)
    let M₁ := Measure.pi fun i ↦ poissonCandidates unitTorusMarkedCentreLaw (rate i)
    let F := physicalResidualScheduleInsertion hB strength ε counterterm m hm q σ g j f x d A S
    ((((P.prod Q).map U).prod (gaussianReal 0 ((‖c‖^2)⁻¹).toNNReal)).prod (M₀.prod M₁)).map F =
      ((P.map (φ.sample W ε)).prod M₁).map
        (physicalClampedScheduleInsertion hB strength ε counterterm m hm q σ g j f x) := by
  intro U c d M₀ M₁ F
  let R₀ (i : Fin (n+1)) := poissonCandidates unitTorusDoubleMarkedCentreLaw (rate i)
  let R₁ (i : Fin (n+1)) := poissonCandidates unitTorusMarkedCentreLaw (rate i)
  letI : ∀ i, IsProbabilityMeasure (R₀ i) := fun _ ↦ poissonCandidates_isProbabilityMeasure _ _
  letI : ∀ i, IsProbabilityMeasure (R₁ i) := fun _ ↦ poissonCandidates_isProbabilityMeasure _ _
  letI : IsProbabilityMeasure M₀ := Measure.pi.instIsProbabilityMeasure R₀
  letI : IsProbabilityMeasure M₁ := Measure.pi.instIsProbabilityMeasure R₁
  have hM := measurePreserving_pairedLocalCubeMollifiedRemainder_coordinate_independent_data
    (M₀.prod M₁) φ W V hε hr A T hA hT hVol
  have hF : Measurable F :=
    measurable_physicalResidualScheduleInsertion hB strength ε counterterm m hm q σ g j f x d A S hA hS
  rw [← hM.map_eq,Measure.map_map hF hM.measurable]
  have hOrig := law_physicalClampedScheduleInsertion_after_raw_resampling φ W V rate A S hA hS hB
    strength ε counterterm m hε hm q σ g j f x
  convert hOrig using 1
  congr 1
  funext p
  have hEq := congrArg Prod.snd (pairedLocalCubeMollifiedRemainder_add φ W V hε r A T hA hT p.1)
  change (U p.1).2+(pairedLocalCubeCoordinate W V r A T hA hT p.1 : ℂ) • d =
    φ.sample (regionalResampledWhiteNoise W V Aᶜ hA.compl) ε p.1 at hEq
  change physicalClampedScheduleInsertion hB strength ε counterterm m hm q σ g j f x
      ((U p.1).2+(pairedLocalCubeCoordinate W V r A T hA hT p.1 : ℂ) • d,physicalRawReplacementSchedule A S p.2) =
    physicalClampedScheduleInsertion hB strength ε counterterm m hm q σ g j f x
      (φ.sample (regionalResampledWhiteNoise W V Aᶜ hA.compl) ε p.1,physicalRawReplacementSchedule A S p.2)
  rw [hEq]

end
end FixedMass
