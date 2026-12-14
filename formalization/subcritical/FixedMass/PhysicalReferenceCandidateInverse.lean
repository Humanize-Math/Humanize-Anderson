import FixedMass.PhysicalCandidateOnlyPhase
import FixedMass.PoissonReferenceCurrentLaw

/-! Borel reference solutions for the actual candidate-only operator. -/

open Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal FixedMass InnerProductSpace NNReal Topology

noncomputable section
namespace FixedMass

local instance physicalReferenceCandidateInverse_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem norm_terminalShiftedInverse_le_absorption
    (m : ℝ) (hm : 0 < m) {σ : ℝ} (hσ : 0 < σ) (U : UnitTorusOperator)
    (hU : ∀ u v, ⟪U u,v⟫_ℂ = ⟪u,U v⟫_ℂ) : ‖terminalShiftedInverse m hm σ U‖ ≤ σ⁻¹ := by
  have hNeg (u v : UnitTorusL2) : ⟪(-U) u,v⟫_ℂ = ⟪u,(-U) v⟫_ℂ := by
    simp only [ContinuousLinearMap.neg_apply,inner_neg_left,inner_neg_right,hU]
  have hZero (u v : UnitTorusL2) :
      ⟪(0 : UnitTorusOperator) u,v⟫_ℂ = ⟪u,(0 : UnitTorusOperator) v⟫_ℂ := by simp
  apply norm_boundedPerturbedDomainInverse_damped_le m hm (-U) (localDamping σ 0 0)
    hNeg (localDamping_inner_symmetric σ 0 0 hZero) hσ
  intro u
  rw [re_inner_localDamping σ 0 0 hZero,zero_mul,add_zero]

def physicalReferenceCandidateInverse {Ω : Type*} [MeasurableSpace Ω]
    (m : ℝ) (hm : 0 < m) (q : ScreeningRadius) (U : ScreeningPotentialSection Ω)
    (σ : ℝ) (f : UnitTorusL2) (p : Ω × UnitTorusCandidate) : UnitTorusL2 :=
  terminalShiftedInverse m hm σ ((physicalCandidateOnlyScreening m hm q U).operator p) f

theorem measurable_physicalReferenceCandidateInverse {Ω : Type*} [MeasurableSpace Ω]
    (m : ℝ) (hm : 0 < m) (q : ScreeningRadius) (U : ScreeningPotentialSection Ω)
    (σ : ℝ) (f : UnitTorusL2) :
    Measurable (physicalReferenceCandidateInverse m hm q U σ f) := by
  let A := physicalCandidateOnlyScreening m hm q U
  have hR := measurable_terminalShiftedInverse_of_apply m hm σ A.operator A.bound_nonneg
    A.operator_norm_le A.operator_measurable
  exact hR.apply_continuousLinearMap f

theorem norm_physicalReferenceCandidateInverse_le {Ω : Type*} [MeasurableSpace Ω]
    (m : ℝ) (hm : 0 < m) (q : ScreeningRadius) (U : ScreeningPotentialSection Ω)
    {σ : ℝ} (hσ : 0 < σ) (f : UnitTorusL2) (p : Ω × UnitTorusCandidate) :
    ‖physicalReferenceCandidateInverse m hm q U σ f p‖ ≤ σ⁻¹*‖f‖ := by
  let A := physicalCandidateOnlyScreening m hm q U
  let R := terminalShiftedInverse m hm σ (A.operator p)
  change ‖R f‖ ≤ σ⁻¹*‖f‖
  exact (R.le_opNorm f).trans (mul_le_mul_of_nonneg_right
    (norm_terminalShiftedInverse_le_absorption m hm hσ (A.operator p)
      (A.operator_inner_symmetric p)) (norm_nonneg _))

theorem indepFun_physicalReferenceCandidateInverse {Ω Ξ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ξ] {P : Measure Ξ} [IsProbabilityMeasure P]
    {D : Set Ξ} (hD : MeasurableSet D) {Z : Ξ → Ω} (hZ : Measurable Z)
    (hInd : IndepFun (D.indicator (fun _ ↦ (1 : ℝ))) Z P)
    (m : ℝ) (hm : 0 < m) (q : ScreeningRadius) (U : ScreeningPotentialSection Ω)
    (σ : ℝ) (f : UnitTorusL2) (rate : ℝ≥0) :
    IndepFun (fun w : Ξ × UnitTorusCandidate ↦ D.indicator (fun _ ↦ (1 : ℝ)) w.1)
      (fun w : Ξ × UnitTorusCandidate ↦ physicalReferenceCandidateInverse m hm q U σ f (Z w.1,w.2))
      (P.prod (poissonCandidates unitTorusMarkedCentreLaw rate)) := by
  letI : IsProbabilityMeasure (poissonCandidates unitTorusMarkedCentreLaw rate) :=
    poissonCandidates_isProbabilityMeasure unitTorusMarkedCentreLaw rate
  exact indepFun_with_independent_right_reference (measurable_const.indicator hD) hZ hInd
    (physicalReferenceCandidateInverse m hm q U σ f) (measurable_physicalReferenceCandidateInverse m hm q U σ f)

set_option maxHeartbeats 850000 in
theorem indepFun_resampled_screeningRare_from_actual_referenceInverse
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (m : ℝ) (hm : 0 < m) {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 < ε)
    (strength counterterm L : ℝ) (q : Fin n → ScreeningRadius) (stage : ScreeningRadius)
    (z : UnitTorus) {M : ℝ} (hReach : stage.width/2 + screeningScheduleInputReach q ≤ M)
    [Nonempty (Metric.closedBall z M)] (A : Set UnitTorus) (hA : MeasurableSet A)
    (hGauss : Metric.closedBall z (M + ε*φ.radius) ⊆ A)
    (C : Fin n → Set UnitTorus) (hC : ∀ i, MeasurableSet (C i))
    (hCandidates : ∀ i, Metric.closedBall z (stage.width/2 + screeningScheduleCentreReach q i) ⊆ C i)
    (σ : ℝ) (f : UnitTorusL2) (rate : ℝ≥0) :
    let μ := physicalScreeningProductLaw P L q
    let E := Metric.closedBall z M
    let inside := screeningRegionalInput φ W hε E A hA C
    let outside := screeningRegionalInput φ W hε E Aᶜ hA.compl (fun i ↦ (C i)ᶜ)
    let U := physicalRegionalScreeningReconstruction m hm hB strength ε counterterm q C hC
    let V := physicalScreeningOnProduct m hm
      (clampedScreeningInitial hB strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)) q
    let D : Set ((Ω × (Fin n → UnitTorusCandidate)) × ScreeningRegionalInput n) :=
      {p | screeningEnergy m hm stage U (p.2,outside p.1) z < 5*stage.delta}
    IndepFun (fun w : ((Ω × (Fin n → UnitTorusCandidate)) × ScreeningRegionalInput n) × UnitTorusCandidate ↦
      D.indicator (fun _ ↦ (1 : ℝ)) w.1)
      (fun w : ((Ω × (Fin n → UnitTorusCandidate)) × ScreeningRegionalInput n) × UnitTorusCandidate ↦
        physicalReferenceCandidateInverse m hm stage V σ f (w.1.1,w.2))
      ((μ.prod (μ.map inside)).prod (poissonCandidates unitTorusMarkedCentreLaw rate)) := by
  intro μ E inside outside U V D
  let ν := μ.map inside
  have hInside : Measurable inside := measurable_screeningRegionalInput φ W hε E A hA C hC
  letI : IsProbabilityMeasure ν := isProbabilityMeasure_map hInside.aemeasurable
  have hOut : Measurable outside :=
    measurable_screeningRegionalInput φ W hε E Aᶜ hA.compl _ (fun i ↦ (hC i).compl)
  let e (p : (Ω × (Fin n → UnitTorusCandidate)) × ScreeningRegionalInput n) :=
    ((p.2,outside p.1),z)
  have he : Measurable e := (measurable_snd.prodMk (hOut.comp measurable_fst)).prodMk measurable_const
  let F (p : (ScreeningRegionalInput n × ScreeningRegionalInput n) × UnitTorus) :=
    screeningEnergy m hm stage U p.1 p.2
  have hF : Measurable F := measurable_screeningEnergy m hm stage U
  have hD : MeasurableSet D := by
    change MeasurableSet {p | (F ∘ e) p < 5*stage.delta}
    exact measurableSet_lt (hF.comp he) measurable_const
  have hInd := indepFun_resampled_screeningRare_from_reference φ W m hm hB hε
    strength counterterm L q stage z hReach A hA hGauss C hC hCandidates
    (id : (Ω × (Fin n → UnitTorusCandidate)) → (Ω × (Fin n → UnitTorusCandidate))) measurable_id
  exact indepFun_physicalReferenceCandidateInverse hD measurable_fst hInd m hm stage V σ f rate

end FixedMass
