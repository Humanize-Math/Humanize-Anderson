import FixedMass.PhysicalCoupledRealBoundary
import FixedMass.PhysicalCandidateOnlyObservable

/-! Identification of the literal activation-weighted add-one phase
with its two frozen analytic real-boundary phases. -/

open Function MeasureTheory PAM4D Set
open scoped BigOperators ContinuousMap FixedMass InnerProductSpace

namespace FixedMass
noncomputable section

local instance physicalCoupledRealInsertion_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

namespace PhysicalCoupledLocationStage

set_option maxHeartbeats 2300000 in
theorem physicalCandidateOnlyInsertionObservable_eq_frozen_of_no_clip
    {J : Type*} {B : ℝ} (hB : 0 ≤ B) (strength ε counterterm : ℝ)
    (ξ ζ : C(UnitTorus, ℂ)) (φ : UnitTorusMollifier) (hε : 0 < ε)
    (S : Set UnitTorus) (hS : MeasurableSet S) (κ : C(UnitTorus, ℝ))
    (hκ : ∀ x, κ x = torusRealMollifier 1 (realMollifierDilation4 ε φ.φ) x)
    (hκ₀ : ∀ x, 0 ≤ κ x) (hMass : (∫ x, κ x) = 1)
    (m : ℝ) (hm : 0 < m) (ss : List PhysicalCoupledLocationStage) (s : PhysicalCoupledLocationStage)
    (u : HistoryMarks (ss++[s])) (v σ : ℝ) (j : Finset J) (f : J → UnitTorusL2) (x : UnitTorus) :
    let r := s.radius.radius
    let g := coupling strength ε
    let d := φ.coordinateProfile hε (localCubeGaussianDirection r S hS)
    let U := localizedGaussianScreeningInitial hB strength ε counterterm ξ d
    let V := localizedGaussianScreeningInitial hB strength ε counterterm ζ d
    let marks := splitHistoryMarksLast s ss u
    let b := splitHistoryLast s ss (realizedHistory m hm v v (ss++[s]) U V u)
    let Vact := physicalScreeningPath m hm V (screeningLocationMarkedSteps (ss.map right) (rightHistoryMarks ss marks.1))
    let Vfix := physicalScreeningPath m hm V (screeningLocationHistorySteps (ss.map right) (rightHistory ss b.1))
    let w := s.right.marked (Fin.addCases marks.2.1.2 marks.2.2)
    let b' := Fin.addCases b.2.1.2 b.2.2
    let Y₀ := frozenPhysicalCandidatePotential strength ε counterterm ζ m hm (ss.map right) (rightHistory ss b.1)
      s.right Vfix b'
    let Y₁ := frozenPhysicalCandidatePotential strength ε counterterm ζ m hm (ss.map right) (rightHistory ss b.1)
      (s.right.withInsertedCentre x) Vfix (Fin.cons true b')
    let D := dampingSquareRoot (unitTorusMollifiedIndicator κ S hS)
    let θ := activationProbability s.radius.delta (screeningEnergy m hm s.radius Vfix v x)
    SharedInputs m hm v v (ss++[s]) U V →
    (∀ y, |g*((ζ+(v : ℂ) • d : C(UnitTorus, ℂ)) y).re| ≤ B/ε^2) →
    physicalCandidateOnlyInsertionObservable m hm s.radius Vact σ g j f ((v,x),w) =
      (θ : ℂ)*(localGaussianPhase m hm Y₁ D σ (g/r^2) g j f (v : ℂ) -
        localGaussianPhase m hm Y₀ D σ (g/r^2) g j f (v : ℂ)) := by
  intro r g d U V marks b Vact Vfix w b' Y₀ Y₁ D θ hShared hNoClip
  let hist := realizedHistory m hm v v ss U V marks.1
  have hSplit := splitHistoryLast_realizedHistory m hm v v ss s U V u
  change b = _ at hSplit
  have hPref : b.1 = hist := congrArg Prod.fst hSplit
  have hFixed (y : UnitTorus) : Vact.value (v,y) = Vfix.value (v,y) := by
    have h := screeningLocationMarkedSteps_value_eq_realizedHistory m hm (ss.map right)
      V V v (rightHistoryMarks ss marks.1) (fun _ ↦ rfl) y
    rw [← rightHistory_realizedHistory_eq m hm v v ss U V
      (sharedInputs_prefix m hm v v ss s U V hShared) marks.1] at h
    change Vact.value (v,y) = (physicalScreeningPath m hm V
      (screeningLocationHistorySteps (ss.map right) (rightHistory ss hist))).value (v,y) at h
    rw [← hPref] at h
    exact h
  have hVop : Vact.operator v = Vfix.operator v := by
    ext f : 1
    apply Lp.ext
    filter_upwards [Vact.operator_coe v f,Vfix.operator_coe v f] with y hy hy'
    rw [hy,hy',hFixed y]
  have hEnergy : screeningEnergy m hm s.radius Vact v x = screeningEnergy m hm s.radius Vfix v x := by
    unfold screeningEnergy
    rw [hVop]
  have hReplay := candidateOnlyOperators_eq_frozen_realized m hm v v ss s U V hShared u x
  have hR₀ : (physicalCandidateOnlyScreening m hm s.radius Vact).operator (v,w) =
      (physicalCandidateOnlyScreening m hm s.radius Vfix).operator (v,s.right.marked (s.right.forcedMarks b')) := by
    have h := hReplay.2.1
    dsimp only [Vfix,b']
    rw [hSplit]
    exact h
  have hR₁ : (physicalCandidateOnlyScreening m hm s.radius Vact).operator (v,insertCandidate (x,(-1 : ℝ)) w) =
      (physicalCandidateOnlyScreening m hm s.radius Vfix).operator
        (v,(s.right.withInsertedCentre x).marked
          ((s.right.withInsertedCentre x).forcedMarks (Fin.cons true b'))) := by
    rw [s.right.marked_forced_withInsertedCentre]
    have h := hReplay.2.2
    dsimp only [Vfix,b']
    rw [hSplit]
    exact h
  have hPhase₀ := physicalCandidateOnlyReadout_eq_localGaussianPhase_of_replay hB strength ε counterterm ζ
    φ hε r S hS κ hκ hκ₀ hMass m hm (ss.map right) (rightHistory ss b.1) s.right b' σ v j f
    ((physicalCandidateOnlyScreening m hm s.radius Vact).operator (v,w)) hR₀ hNoClip
  have hPhase₁ := physicalCandidateOnlyReadout_eq_localGaussianPhase_of_replay hB strength ε counterterm ζ
    φ hε r S hS κ hκ hκ₀ hMass m hm (ss.map right) (rightHistory ss b.1) (s.right.withInsertedCentre x)
    (Fin.cons true b') σ v j f ((physicalCandidateOnlyScreening m hm s.radius Vact).operator
      (v,insertCandidate (x,(-1 : ℝ)) w)) hR₁ hNoClip
  change physicalScreeningPhaseReadout m hm σ g j f
    ((physicalCandidateOnlyScreening m hm s.radius Vact).operator (v,w)) =
    localGaussianPhase m hm Y₀ D σ (g/r^2) g j f (v : ℂ) at hPhase₀
  change physicalScreeningPhaseReadout m hm σ g j f
    ((physicalCandidateOnlyScreening m hm s.radius Vact).operator (v,insertCandidate (x,(-1 : ℝ)) w)) =
    localGaussianPhase m hm Y₁ D σ (g/r^2) g j f (v : ℂ) at hPhase₁
  simp only [physicalCandidateOnlyInsertionObservable,physicalCandidateOnlyPhase,hEnergy,hPhase₀,hPhase₁,θ]

end PhysicalCoupledLocationStage
end
end FixedMass
