import FixedMass.PhysicalCoupledCountedSplit
import FixedMass.PhysicalCoupledReplayWholePhase
import FixedMass.PhysicalCoupledResidualEnvelope

/-! In each actual count fibre, the raw Poisson coordinates reproduce
the conditional readout, the original reference energy and rare event. -/

open Function MeasureTheory PAM4D Set
open scoped BigOperators ContinuousMap FixedMass InnerProductSpace

namespace FixedMass
noncomputable section

local instance physicalCoupledCountedResidualReplay_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1300000 in
theorem physicalResidualScheduleInsertion_eq_countedConditionalInsertion
    {J : Type*} {n : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (strength ε counterterm m : ℝ) (hm : 0 < m) (q : Fin (n+1) → ScreeningRadius)
    (σ g : ℝ) (j : Finset J) (f : J → UnitTorusL2) (x : UnitTorus)
    (ξ ζ d : C(UnitTorus, ℂ)) (v : ℝ)
    (k₀ k₁ : Fin (n+1) → ℕ) (c₀ : ∀ i, Fin (k₀ i) → UnitTorus) (c₁ : ∀ i, Fin (k₁ i) → UnitTorus)
    (m₀ : ∀ i, Fin (k₀ i) → ℝ × ℝ) (m₁ : ∀ i, Fin (k₁ i) → ℝ)
    (z : UnitTorus) (A : Set UnitTorus) (R : ℝ) (hA : A ⊆ Metric.closedBall z R) :
    let w₀ := unitTorusPoissonScheduleAtCountsWithMarks k₀ c₀ m₀
    let w₁ := unitTorusPoissonScheduleAtCountsWithMarks k₁ c₁ m₁
    let S (i : Fin (n+1)) := Metric.closedBall z (physicalCoupledStageRegionRadius R q i)
    let ss := physicalCountedCoupledPrefix k₀ k₁ q c₀ c₁ z A R
    let s := physicalCountedCoupledLast k₀ k₁ q c₀ c₁ z A R
    let u := physicalCountedCoupledMarkTableSplit k₀ k₁ q c₀ c₁ z A R (m₀,m₁)
    physicalResidualScheduleInsertion hB strength ε counterterm m hm q σ g j f x d A S (((ξ,ζ),v),(w₀,w₁)) =
      PhysicalCoupledLocationStage.actualConditionalInsertion m hm ss s
        (localizedGaussianScreeningInitial hB strength ε counterterm ζ d) σ g j f x (v,u) := by
  intro w₀ w₁ S ss s u
  let w := physicalRawReplacementSchedule A S (w₀,w₁)
  let rawMarks := physicalRawCoupledScheduleMarkTable z A R (physicalCountedPoissonCentres k₀ k₁ q c₀ c₁)
    (physicalCountedPoissonRawMarks k₀ k₁ q c₀ c₁ (m₀,m₁))
  have hReplay := (physicalCountedCoupledMarkTable_replays k₀ k₁ q c₀ c₁ m₀ m₁ z A R hA v).2
  have hCast := PhysicalCoupledLocationStage.rightMarkedSteps_castMarks (Ω := ℝ)
    (physicalCountedCoupledSchedule_split k₀ k₁ q c₀ c₁ z A R) rawMarks
  rw [← hCast] at hReplay
  exact PhysicalCoupledLocationStage.physicalClampedScheduleInsertion_eq_actualConditionalInsertion_of_full_replay
    hB strength ε counterterm m hm q σ g j f ζ d v x w ss s u rfl hReplay

set_option maxHeartbeats 1300000 in
theorem physicalResidualReferenceEnergy_eq_countedFrozenReference
    {J : Type*} {n : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (strength ε counterterm m : ℝ) (hm : 0 < m) (q : Fin (n+1) → ScreeningRadius)
    (σ : ℝ) (j : Finset J) (f : J → UnitTorusL2) (x : UnitTorus)
    (ξ ζ d : C(UnitTorus, ℂ)) (v : ℝ)
    (k₀ k₁ : Fin (n+1) → ℕ) (c₀ : ∀ i, Fin (k₀ i) → UnitTorus) (c₁ : ∀ i, Fin (k₁ i) → UnitTorus)
    (m₀ : ∀ i, Fin (k₀ i) → ℝ × ℝ) (m₁ : ∀ i, Fin (k₁ i) → ℝ)
    (z : UnitTorus) (A : Set UnitTorus) (R : ℝ) (hA : A ⊆ Metric.closedBall z R)
    (E : Set UnitTorus) (hE : MeasurableSet E) :
    let w₀ := unitTorusPoissonScheduleAtCountsWithMarks k₀ c₀ m₀
    let w₁ := unitTorusPoissonScheduleAtCountsWithMarks k₁ c₁ m₁
    let ss := physicalCountedCoupledPrefix k₀ k₁ q c₀ c₁ z A R
    let s := physicalCountedCoupledLast k₀ k₁ q c₀ c₁ z A R
    let u := physicalCountedCoupledMarkTableSplit k₀ k₁ q c₀ c₁ z A R (m₀,m₁)
    let U := localizedGaussianScreeningInitial hB strength ε counterterm ξ d
    let V := localizedGaussianScreeningInitial hB strength ε counterterm ζ d
    PhysicalCoupledLocationStage.SharedInputs m hm v v (ss++[s]) U V →
    physicalResidualReferenceEnergy hB strength ε counterterm m hm q σ j f d E hE (((ξ,ζ),v),(w₀,w₁)) =
      PhysicalCoupledLocationStage.leftFrozenReferenceEnergy m hm ss s U hE σ j f
        (PhysicalCoupledLocationStage.realizedHistory m hm v v (ss++[s]) U V u) v := by
  intro w₀ w₁ ss s u U V hShared
  let w := physicalRawOriginalSchedule w₀
  let rawMarks := physicalRawCoupledScheduleMarkTable z A R (physicalCountedPoissonCentres k₀ k₁ q c₀ c₁)
    (physicalCountedPoissonRawMarks k₀ k₁ q c₀ c₁ (m₀,m₁))
  have hReplay := (physicalCountedCoupledMarkTable_replays k₀ k₁ q c₀ c₁ m₀ m₁ z A R hA v).1
  have hCast := PhysicalCoupledLocationStage.leftMarkedSteps_castMarks (Ω := ℝ)
    (physicalCountedCoupledSchedule_split k₀ k₁ q c₀ c₁ z A R) rawMarks
  rw [← hCast] at hReplay
  have hOp := PhysicalCoupledLocationStage.physicalClampedScheduleCandidateOnlyOperator_eq_leftFrozenCandidateReadOperator_of_full_replay
    hB strength ε counterterm m hm q ξ ζ d v x w ss s u rfl hReplay hShared
  unfold physicalResidualReferenceEnergy PhysicalCoupledLocationStage.leftFrozenReferenceEnergy
  change (∑ i ∈ j, localResolventEnergy E hE (q (Fin.last n)).radius
    (terminalShiftedInverse m hm σ (physicalClampedScheduleCandidateOnlyOperator hB strength ε counterterm m hm q
      (ξ+(v : ℂ) • d,w))) (f i)) = _
  rw [hOp]
  rfl

set_option maxHeartbeats 1300000 in
theorem physicalResidualInsertedRare_iff_countedFrozenRare
    {n : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (strength ε counterterm m : ℝ) (hm : 0 < m) (q : Fin (n+1) → ScreeningRadius)
    (x : UnitTorus) (ξ ζ d : C(UnitTorus, ℂ)) (v : ℝ)
    (k₀ k₁ : Fin (n+1) → ℕ) (c₀ : ∀ i, Fin (k₀ i) → UnitTorus) (c₁ : ∀ i, Fin (k₁ i) → UnitTorus)
    (m₀ : ∀ i, Fin (k₀ i) → ℝ × ℝ) (m₁ : ∀ i, Fin (k₁ i) → ℝ)
    (z : UnitTorus) (A : Set UnitTorus) (R : ℝ) (hA : A ⊆ Metric.closedBall z R) :
    let w₀ := unitTorusPoissonScheduleAtCountsWithMarks k₀ c₀ m₀
    let w₁ := unitTorusPoissonScheduleAtCountsWithMarks k₁ c₁ m₁
    let S (i : Fin (n+1)) := Metric.closedBall z (physicalCoupledStageRegionRadius R q i)
    let ss := physicalCountedCoupledPrefix k₀ k₁ q c₀ c₁ z A R
    let s := physicalCountedCoupledLast k₀ k₁ q c₀ c₁ z A R
    let u := physicalCountedCoupledMarkTableSplit k₀ k₁ q c₀ c₁ z A R (m₀,m₁)
    let U := localizedGaussianScreeningInitial hB strength ε counterterm ξ d
    let V := localizedGaussianScreeningInitial hB strength ε counterterm ζ d
    PhysicalCoupledLocationStage.SharedInputs m hm v v (ss++[s]) U V →
    (((((ξ,ζ),v),(w₀,w₁)) ∈ physicalResidualInsertedRare hB strength ε counterterm m hm q d A S x) ↔
      v ∈ physicalActivationScoreEvent m hm s.radius
        (PhysicalCoupledLocationStage.rightFrozenPrefix m hm ss s V
          (PhysicalCoupledLocationStage.realizedHistory m hm v v (ss++[s]) U V u)) x) := by
  intro w₀ w₁ S ss s u U V hShared
  let w := physicalRawReplacementSchedule A S (w₀,w₁)
  let rawMarks := physicalRawCoupledScheduleMarkTable z A R (physicalCountedPoissonCentres k₀ k₁ q c₀ c₁)
    (physicalCountedPoissonRawMarks k₀ k₁ q c₀ c₁ (m₀,m₁))
  have hReplay := (physicalCountedCoupledMarkTable_replays k₀ k₁ q c₀ c₁ m₀ m₁ z A R hA v).2
  have hCast := PhysicalCoupledLocationStage.rightMarkedSteps_castMarks (Ω := ℝ)
    (physicalCountedCoupledSchedule_split k₀ k₁ q c₀ c₁ z A R) rawMarks
  rw [← hCast] at hReplay
  have hEnergy := PhysicalCoupledLocationStage.physicalClampedScheduleEnergy_eq_rightFrozenPrefix_of_full_replay
    hB strength ε counterterm m hm q ξ ζ d v x w ss s u rfl hReplay hShared
  change physicalClampedScheduleEnergy hB strength ε counterterm m hm (q ∘ Fin.castSucc) (q (Fin.last n)) x
      (ζ+(v : ℂ) • d,fun i ↦ w i.castSucc) < 5*(q (Fin.last n)).delta ↔ _
  rw [hEnergy]
  rfl

end
end FixedMass
