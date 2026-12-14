import FixedMass.PhysicalCoupledMarksMeasurable
import FixedMass.PhysicalCandidateOnlyObservable
import FixedMass.ScreeningPhysicalFreshMarks

/-! The actual insertion observable under the common finite marks is
measurable in the Gaussian coordinate and in the original fresh marks. -/

open Function MeasureTheory PAM4D Set
open scoped BigOperators FixedMass InnerProductSpace

namespace FixedMass
noncomputable section

local instance physicalCoupledConditionalInsertion_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem ScreeningLocationStage.measurable_marked (s : ScreeningLocationStage) : Measurable s.marked :=
  (measurable_candidate_mk s.count).comp
    (measurable_pi_lambda _ fun i ↦ measurable_const.prodMk (measurable_pi_apply i))

namespace PhysicalCoupledLocationStage

def actualConditionalInsertion
    {J : Type*} (m : ℝ) (hm : 0 < m) (ss : List PhysicalCoupledLocationStage)
    (s : PhysicalCoupledLocationStage) (V : ScreeningPotentialSection ℝ)
    (σ g : ℝ) (j : Finset J) (f : J → UnitTorusL2) (x : UnitTorus)
    (p : ℝ × HistoryMarks (ss++[s])) : ℂ :=
    let marks := splitHistoryMarksLast s ss p.2
    let Vact := physicalScreeningPath m hm V (screeningLocationMarkedSteps (ss.map right) (rightHistoryMarks ss marks.1))
    let w := s.right.marked (Fin.addCases marks.2.1.2 marks.2.2)
    physicalCandidateOnlyInsertionObservable m hm s.radius Vact σ g j f ((p.1,x),w)

theorem norm_actualConditionalInsertion_le_two
    {J : Type*} (m : ℝ) (hm : 0 < m) (ss : List PhysicalCoupledLocationStage)
    (s : PhysicalCoupledLocationStage) (V : ScreeningPotentialSection ℝ)
    {σ g : ℝ} (hσ : 0 < σ) (hg : 0 < g) (j : Finset J) (f : J → UnitTorusL2) (x : UnitTorus)
    (p : ℝ × HistoryMarks (ss++[s])) :
    ‖actualConditionalInsertion m hm ss s V σ g j f x p‖ ≤ 2 :=
  norm_physicalCandidateOnlyInsertionObservable_le_two m hm s.radius _ hσ hg j f _

set_option maxHeartbeats 1300000 in
theorem measurable_actualConditionalInsertion
    {J : Type*} (m : ℝ) (hm : 0 < m) (ss : List PhysicalCoupledLocationStage)
    (s : PhysicalCoupledLocationStage) (V : ScreeningPotentialSection ℝ)
    (σ g : ℝ) (j : Finset J) (f : J → UnitTorusL2) (x : UnitTorus) :
    Measurable (actualConditionalInsertion m hm ss s V σ g j f x) := by
  let ls := ss.map right
  let R (u : HistoryMarks (ss++[s])) := splitHistoryMarksLast s ss u
  let marks (u : HistoryMarks (ss++[s])) := rightHistoryMarks ss (R u).1
  let a (u : HistoryMarks (ss++[s])) (i : Fin ls.length) :=
    (ls.get i).marked (screeningLocationMarksAt ls (marks u) i)
  let w (u : HistoryMarks (ss++[s])) := s.right.marked (Fin.addCases (R u).2.1.2 (R u).2.2)
  let q (i : Fin ls.length) := (ls.get i).radius
  let U := physicalScreeningOnProduct m hm V q
  have hR : Measurable R := measurable_splitHistoryMarksLast s ss
  have hMarks : Measurable marks := (measurable_rightHistoryMarks ss).comp hR.fst
  have hA : Measurable a := measurable_pi_lambda _ fun i ↦ (ls.get i).measurable_marked.comp
    ((measurable_pi_apply i).comp ((measurePreserving_screeningLocationMarksAt ls).measurable.comp hMarks))
  have hW : Measurable w := by
    apply s.right.measurable_marked.comp
    apply measurable_pi_lambda
    intro i
    refine Fin.addCases (fun k ↦ ?_) (fun k ↦ ?_) i
    · simpa only [Fin.addCases_left] using (measurable_pi_apply k).comp hR.snd.fst.snd
    · simpa only [Fin.addCases_right] using (measurable_pi_apply k).comp hR.snd.snd
  have hEq (u : ℝ × HistoryMarks (ss++[s])) :
      actualConditionalInsertion m hm ss s V σ g j f x u =
        physicalCandidateOnlyInsertionObservable m hm s.radius U σ g j f (((u.1,a u.2),x),w u.2) := by
    let W := physicalScreeningPath m hm V (screeningLocationMarkedSteps ls (marks u.2))
    have hVal (y : UnitTorus) : W.value (u.1,y) = U.value ((u.1,a u.2),y) := by
      dsimp only [W,U]
      rw [screeningLocationMarkedSteps_eq_ofFn,physicalScreeningOnProduct_eq_path]
      exact physicalScreeningPath_ofFn_eq_of_sameEntries m hm V (V.pullback Prod.fst measurable_fst)
        _ _ u.1 (u.1,a u.2) (fun _ ↦ rfl) (fun _ _ ↦ Iff.rfl) (fun _ ↦ rfl) y
    exact physicalCandidateOnlyInsertionObservable_eq_of_sameEntries m hm s.radius W U σ g j f
      u.1 (u.1,a u.2) x (w u.2) (w u.2) (fun _ ↦ Iff.rfl) hVal
  rw [funext hEq]
  exact (measurable_physicalCandidateOnlyInsertionObservable m hm s.radius U σ g j f).comp
    (((measurable_fst.prodMk (hA.comp measurable_snd)).prodMk measurable_const).prodMk
      (hW.comp measurable_snd))

end PhysicalCoupledLocationStage
end
end FixedMass
