import FixedMass.PhysicalFrozenCandidateGaussianPhase
import FixedMass.PhysicalCandidateOnlyRealized

/-! The additional activated Poisson centre is an actual first entry of
the frozen current-stage data. -/

open Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal FixedMass InnerProductSpace NNReal

noncomputable section
namespace FixedMass

local instance physicalFrozenInsertedStage_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def ScreeningLocationStage.withInsertedCentre (s : ScreeningLocationStage) (x : UnitTorus) :
    ScreeningLocationStage :=
  ⟨s.radius,s.count+1,Fin.cons x s.centre⟩

theorem ScreeningLocationStage.marked_withInsertedCentre
    (s : ScreeningLocationStage) (x : UnitTorus) (a : ℝ) (u : Fin s.count → ℝ) :
    (s.withInsertedCentre x).marked (Fin.cons a u) = insertCandidate (x,a) (s.marked u) := by
  let e := (MeasurableEquiv.piFinSuccAbove
    (fun _ : Fin (s.count+1) ↦ UnitTorus × ℝ) (0 : Fin (s.count+1))).symm
  change candidateMk (s.count+1)
    (fun i ↦ (Fin.cons x s.centre i,Fin.cons a u i)) =
      candidateMk (s.count+1) (e ((x,a),(s.marked u).2))
  congr 1
  funext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp only [Fin.cons_zero,e,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,
      Equiv.coe_fn_mk,Fin.insertNth_apply_same]
  · have hJ : e ((x,a),(s.marked u).2) j.succ = (s.marked u).2 j := by
      rw [← Fin.succAbove_zero_apply]
      simp only [e,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,Equiv.coe_fn_mk,
        Fin.insertNth_apply_succAbove]
    rw [hJ]
    simp only [Fin.cons_succ,ScreeningLocationStage.marked,candidateMk]

theorem ScreeningLocationStage.marked_forced_withInsertedCentre
    (s : ScreeningLocationStage) (x : UnitTorus) (b : Fin s.count → Bool) :
    (s.withInsertedCentre x).marked ((s.withInsertedCentre x).forcedMarks (Fin.cons true b)) =
      insertCandidate (x,(-1 : ℝ)) (s.marked (s.forcedMarks b)) := by
  have h : (s.withInsertedCentre x).forcedMarks (Fin.cons true b) =
      Fin.cons (-1 : ℝ) (s.forcedMarks b) := by
    funext i
    refine Fin.cases ?_ (fun j ↦ ?_) i <;>
      simp only [ScreeningLocationStage.forcedMarks,Fin.cons_zero,Fin.cons_succ,if_true]
  rw [h]
  exact s.marked_withInsertedCentre x (-1) (s.forcedMarks b)

theorem ScreeningLocationStage.activePattern_withInsertedCentre
    {Ω : Type*} [MeasurableSpace Ω] (s : ScreeningLocationStage) (x : UnitTorus)
    (m : ℝ) (hm : 0 < m) (U : ScreeningPotentialSection Ω) (p : Ω) (u : Fin s.count → ℝ) :
    (s.withInsertedCentre x).activePattern m hm U p (Fin.cons (-1 : ℝ) u) =
      Fin.cons true (s.activePattern m hm U p u) := by
  funext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · have h : (-1 : ℝ) ≤ activationProbability s.radius.delta (screeningEnergy m hm s.radius U p x) :=
      (by norm_num : (-1 : ℝ) ≤ 0).trans (activationProfile_nonneg _)
    simpa only [ScreeningLocationStage.activePattern,ScreeningLocationStage.withInsertedCentre,
      Fin.cons_zero,decide_eq_true_eq] using h
  · simp only [ScreeningLocationStage.activePattern,ScreeningLocationStage.withInsertedCentre,Fin.cons_succ]

theorem physicalCandidateOnlyScreening_insert_operator_eq_realized
    {Ω : Type*} [MeasurableSpace Ω] (m : ℝ) (hm : 0 < m)
    (s : ScreeningLocationStage) (U V : ScreeningPotentialSection Ω) (p : Ω)
    (u : Fin s.count → ℝ) (x : UnitTorus) (hV : ∀ y : UnitTorus, U.value (p,y) = V.value (p,y)) :
    let b := s.activePattern m hm V p u
    (physicalCandidateOnlyScreening m hm s.radius U).operator
        (p,insertCandidate (x,(-1 : ℝ)) (s.marked u)) =
      (physicalCandidateOnlyScreening m hm s.radius V).operator
        (p,insertCandidate (x,(-1 : ℝ)) (s.marked (s.forcedMarks b))) := by
  intro b
  have h := physicalCandidateOnlyScreening_operator_eq_realized m hm (s.withInsertedCentre x)
    U V p (Fin.cons (-1 : ℝ) u) hV
  dsimp only at h
  rw [s.activePattern_withInsertedCentre x m hm V p u,s.marked_withInsertedCentre x (-1) u,
    s.marked_forced_withInsertedCentre x b] at h
  exact h

end FixedMass
