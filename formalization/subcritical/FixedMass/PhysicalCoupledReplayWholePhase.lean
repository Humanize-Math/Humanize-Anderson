import FixedMass.PhysicalCoupledConditionalInsertion
import FixedMass.PhysicalCoupledCountedRealInsertion
import FixedMass.PhysicalCoupledReferenceReplay
import FixedMass.PhysicalCoupledFrozenReadouts
import FixedMass.PhysicalCoupledFrozenPrefixReplay
import FixedMass.PhysicalCoupledRareIndependence

/-! Whole left and right marked histories give the actual reference
operator and the actual insertion readout in the conditional experiment. -/

open Function MeasureTheory PAM4D Set
open scoped BigOperators ContinuousMap FixedMass InnerProductSpace

namespace FixedMass
noncomputable section

local instance physicalCoupledReplayWholePhase_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem forall₂_screeningProductSteps_of_constCandidates
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (p : Ω) (q : Fin n → ScreeningRadius)
    (w : Fin n → UnitTorusCandidate) (t : ℝ) (ss : List (ScreeningStep ℝ))
    (h : List.Forall₂ (fun a b : ScreeningStep ℝ ↦ a.radius = b.radius ∧ (a.candidates t).sameEntries (b.candidates t))
      ss (List.ofFn fun i ↦ ⟨q i,fun _ ↦ w i,measurable_const⟩)) :
    List.Forall₂ (fun a b ↦ a.radius = b.radius ∧ (a.candidates t).sameEntries (b.candidates (p,w)))
      ss (screeningProductSteps q) := by
  have hL : ss.length = n := by simpa only [List.length_ofFn] using h.length_eq
  refine List.forall₂_of_length_eq_of_get (by simpa only [screeningProductSteps,List.length_ofFn] using hL) ?_
  intro i hi hj
  have hI := h.get hi (by simpa only [screeningProductSteps,List.length_ofFn] using hj)
  simpa only [screeningProductSteps,List.get_ofFn] using hI

namespace PhysicalCoupledLocationStage

set_option maxHeartbeats 1300000 in
theorem physicalClampedScheduleInsertion_eq_actualConditionalInsertion_of_full_replay
    {J : Type*} {n : ℕ} {B : ℝ} (hB : 0 ≤ B) (strength ε counterterm m : ℝ) (hm : 0 < m)
    (q : Fin (n+1) → ScreeningRadius) (σ g : ℝ) (j : Finset J) (f : J → UnitTorusL2)
    (ζ d : C(UnitTorus, ℂ)) (v : ℝ) (x : UnitTorus) (w : Fin (n+1) → UnitTorusCandidate)
    (ss : List PhysicalCoupledLocationStage) (s : PhysicalCoupledLocationStage)
    (u : HistoryMarks (ss++[s])) (hRadius : s.radius = q (Fin.last n))
    (h : List.Forall₂ (fun a b : ScreeningStep ℝ ↦ a.radius = b.radius ∧ (a.candidates v).sameEntries (b.candidates v))
      (screeningLocationMarkedSteps ((ss++[s]).map right) (rightHistoryMarks (ss++[s]) u))
      (List.ofFn fun i ↦ ⟨q i,fun _ ↦ w i,measurable_const⟩)) :
    physicalClampedScheduleInsertion hB strength ε counterterm m hm q σ g j f x (ζ+(v : ℂ) • d,w) =
      actualConditionalInsertion m hm ss s (localizedGaussianScreeningInitial hB strength ε counterterm ζ d)
        σ g j f x (v,u) := by
  let marks := splitHistoryMarksLast s ss u
  let ls := (screeningLocationMarkedSteps (ss.map right) (rightHistoryMarks ss marks.1) : List (ScreeningStep ℝ))
  let a : ScreeningStep ℝ := ⟨s.radius,fun _ ↦ s.right.marked (Fin.addCases marks.2.1.2 marks.2.2),measurable_const⟩
  rw [rightMarkedSteps_splitLast,List.ofFn_succ',List.concat_eq_append] at h
  have h₀ := list_forall₂_prefix_and_last h
  have hTail := forall₂_screeningProductSteps_of_constCandidates (ζ+(v : ℂ) • d) (q ∘ Fin.castSucc)
    (w ∘ Fin.castSucc) v ls h₀.1
  exact physicalClampedScheduleInsertion_eq_localized_history hB strength ε counterterm m hm q σ g j f ζ d v x w
    ls a hTail hRadius h₀.2.2

set_option maxHeartbeats 1300000 in
theorem physicalClampedScheduleCandidateOnlyOperator_eq_leftFrozenCandidateReadOperator_of_full_replay
    {n : ℕ} {B : ℝ} (hB : 0 ≤ B) (strength ε counterterm m : ℝ) (hm : 0 < m)
    (q : Fin (n+1) → ScreeningRadius) (ξ ζ d : C(UnitTorus, ℂ)) (v : ℝ) (x : UnitTorus)
    (w : Fin (n+1) → UnitTorusCandidate) (ss : List PhysicalCoupledLocationStage)
    (s : PhysicalCoupledLocationStage) (u : HistoryMarks (ss++[s])) (hRadius : s.radius = q (Fin.last n))
    (h : List.Forall₂ (fun a b : ScreeningStep ℝ ↦ a.radius = b.radius ∧ (a.candidates v).sameEntries (b.candidates v))
      (screeningLocationMarkedSteps ((ss++[s]).map left) (leftHistoryMarks (ss++[s]) u))
      (List.ofFn fun i ↦ ⟨q i,fun _ ↦ w i,measurable_const⟩)) :
    let U := localizedGaussianScreeningInitial hB strength ε counterterm ξ d
    let V := localizedGaussianScreeningInitial hB strength ε counterterm ζ d
    SharedInputs m hm v v (ss++[s]) U V →
    physicalClampedScheduleCandidateOnlyOperator hB strength ε counterterm m hm q (ξ+(v : ℂ) • d,w) =
      leftFrozenCandidateReadOperator m hm ss s U (realizedHistory m hm v v (ss++[s]) U V u) v := by
  intro U V hShared
  let marks := splitHistoryMarksLast s ss u
  let ls := (screeningLocationMarkedSteps (ss.map left) (leftHistoryMarks ss marks.1) : List (ScreeningStep ℝ))
  let a : ScreeningStep ℝ := ⟨s.radius,fun _ ↦ s.left.marked (Fin.addCases marks.2.1.1 marks.2.2),measurable_const⟩
  rw [leftMarkedSteps_splitLast,List.ofFn_succ',List.concat_eq_append] at h
  have h₀ := list_forall₂_prefix_and_last h
  have hTail := forall₂_screeningProductSteps_of_constCandidates (ξ+(v : ℂ) • d) (q ∘ Fin.castSucc)
    (w ∘ Fin.castSucc) v ls h₀.1
  have hOp := physicalClampedScheduleCandidateOnlyOperator_eq_localized_history hB strength ε counterterm m hm q ξ d v w
    ls a hTail hRadius h₀.2.2
  exact hOp.trans (leftFrozenCandidateReadOperator_eq_realized m hm ss s U V v u x hShared).symm

set_option maxHeartbeats 1300000 in
theorem physicalClampedScheduleEnergy_eq_rightFrozenPrefix_of_full_replay
    {n : ℕ} {B : ℝ} (hB : 0 ≤ B) (strength ε counterterm m : ℝ) (hm : 0 < m)
    (q : Fin (n+1) → ScreeningRadius) (ξ ζ d : C(UnitTorus, ℂ)) (v : ℝ) (x : UnitTorus)
    (w : Fin (n+1) → UnitTorusCandidate) (ss : List PhysicalCoupledLocationStage)
    (s : PhysicalCoupledLocationStage) (u : HistoryMarks (ss++[s])) (hRadius : s.radius = q (Fin.last n))
    (h : List.Forall₂ (fun a b : ScreeningStep ℝ ↦ a.radius = b.radius ∧ (a.candidates v).sameEntries (b.candidates v))
      (screeningLocationMarkedSteps ((ss++[s]).map right) (rightHistoryMarks (ss++[s]) u))
      (List.ofFn fun i ↦ ⟨q i,fun _ ↦ w i,measurable_const⟩)) :
    let U := localizedGaussianScreeningInitial hB strength ε counterterm ξ d
    let V := localizedGaussianScreeningInitial hB strength ε counterterm ζ d
    SharedInputs m hm v v (ss++[s]) U V →
    physicalClampedScheduleEnergy hB strength ε counterterm m hm (q ∘ Fin.castSucc) (q (Fin.last n)) x
      (ζ+(v : ℂ) • d,fun i ↦ w i.castSucc) =
      screeningEnergy m hm s.radius (rightFrozenPrefix m hm ss s V
        (realizedHistory m hm v v (ss++[s]) U V u)) v x := by
  intro U V hShared
  let marks := splitHistoryMarksLast s ss u
  let ls := (screeningLocationMarkedSteps (ss.map right) (rightHistoryMarks ss marks.1) : List (ScreeningStep ℝ))
  let p := (ζ+(v : ℂ) • d,fun i : Fin n ↦ w i.castSucc)
  let V₀ := clampedScreeningInitial hB strength ε counterterm
    (id : C(UnitTorus, ℂ) → C(UnitTorus, ℂ)) measurable_id
  let P := physicalScreeningOnProduct m hm V₀ (q ∘ Fin.castSucc)
  let Q := physicalScreeningPath m hm V ls
  let R := rightFrozenPrefix m hm ss s V (realizedHistory m hm v v (ss++[s]) U V u)
  rw [rightMarkedSteps_splitLast,List.ofFn_succ',List.concat_eq_append] at h
  have h₀ := list_forall₂_prefix_and_last h
  have hTail := forall₂_screeningProductSteps_of_constCandidates p.1 (q ∘ Fin.castSucc) p.2 v ls h₀.1
  have hQ (y : UnitTorus) : Q.value (v,y) = P.value (p,y) := by
    dsimp only [Q,P]
    rw [physicalScreeningOnProduct_eq_path]
    exact physicalScreeningPath_eq_of_forall₂_sameEntries m hm V (V₀.pullback Prod.fst measurable_fst)
      v p ls _ hTail (fun _ ↦ rfl) y
  have hOp : Q.operator v = P.operator p := by
    ext f : 1
    apply Lp.ext
    filter_upwards [Q.operator_coe v f,P.operator_coe p f] with y hy hy'
    rw [hy,hy',hQ y]
  have hR : R.operator v = Q.operator v := rightFrozenPrefix_operator_eq_actual m hm ss s U V v u hShared
  change screeningEnergy m hm (q (Fin.last n)) P p x = screeningEnergy m hm s.radius R v x
  rw [← hRadius]
  unfold screeningEnergy
  rw [hR,hOp]

end PhysicalCoupledLocationStage
end
end FixedMass
