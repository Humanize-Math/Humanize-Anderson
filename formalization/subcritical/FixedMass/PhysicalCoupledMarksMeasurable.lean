import FixedMass.PhysicalCoupledFinalHistory
import FixedMass.PhysicalScreeningHistoryLaw

/-! Borel projections from the coupled mark arrays to each actual
marked marginal, including the last draw. -/

open Function MeasureTheory PAM4D

namespace FixedMass
noncomputable section
namespace PhysicalCoupledLocationStage

theorem measurable_leftHistoryMarks (ss : List PhysicalCoupledLocationStage) :
    Measurable (leftHistoryMarks ss) := by
  induction ss with
  | nil => exact measurable_const
  | cons s ss ih =>
      let a (u : s.Marks) (i : Fin s.left.count) : ℝ := Fin.addCases u.1.1 u.2 i
      have ha : Measurable a := by
        apply measurable_pi_lambda
        intro i
        refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
        · simpa only [a,Fin.addCases_left] using (measurable_pi_apply j).comp measurable_fst.fst
        · simpa only [a,Fin.addCases_right] using (measurable_pi_apply j).comp measurable_snd
      change Measurable (fun u : s.Marks × HistoryMarks ss ↦ (a u.1,leftHistoryMarks ss u.2))
      exact (ha.comp measurable_fst).prodMk (ih.comp measurable_snd)

theorem measurable_rightHistoryMarks (ss : List PhysicalCoupledLocationStage) :
    Measurable (rightHistoryMarks ss) := by
  induction ss with
  | nil => exact measurable_const
  | cons s ss ih =>
      let a (u : s.Marks) (i : Fin s.right.count) : ℝ := Fin.addCases u.1.2 u.2 i
      have ha : Measurable a := by
        apply measurable_pi_lambda
        intro i
        refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
        · simpa only [a,Fin.addCases_left] using (measurable_pi_apply j).comp measurable_fst.snd
        · simpa only [a,Fin.addCases_right] using (measurable_pi_apply j).comp measurable_snd
      change Measurable (fun u : s.Marks × HistoryMarks ss ↦ (a u.1,rightHistoryMarks ss u.2))
      exact (ha.comp measurable_fst).prodMk (ih.comp measurable_snd)

theorem measurable_splitHistoryMarksLast (s : PhysicalCoupledLocationStage)
    (ss : List PhysicalCoupledLocationStage) : Measurable (splitHistoryMarksLast s ss) := by
  induction ss with
  | nil => exact measurable_const.prodMk measurable_fst
  | cons a ss ih =>
      let r (u : HistoryMarks ((a::ss)++[s])) := splitHistoryMarksLast s ss u.2
      have hr : Measurable r := ih.comp measurable_snd
      change Measurable (fun u : HistoryMarks ((a::ss)++[s]) ↦ ((u.1,(r u).1),(r u).2))
      exact (measurable_fst.prodMk hr.fst).prodMk hr.snd

end PhysicalCoupledLocationStage
end
end FixedMass
