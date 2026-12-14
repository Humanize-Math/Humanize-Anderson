import FixedMass.PhysicalCoupledFrozenReadouts

/-! The two frozen prefix fields agree with their genuinely screened
marked prefixes on any realized history. -/

open Function MeasureTheory PAM4D Set
open scoped BigOperators FixedMass InnerProductSpace

namespace FixedMass
noncomputable section

local instance physicalCoupledFrozenPrefixReplay_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

namespace PhysicalCoupledLocationStage

theorem leftFrozenPrefix_operator_eq_actual
    (m : ℝ) (hm : 0 < m) (ss : List PhysicalCoupledLocationStage) (s : PhysicalCoupledLocationStage)
    (U V : ScreeningPotentialSection ℝ) (v : ℝ) (u : HistoryMarks (ss++[s])) :
    let b := realizedHistory m hm v v (ss++[s]) U V u
    let marks := splitHistoryMarksLast s ss u
    (leftFrozenPrefix m hm ss s U b).operator v = (physicalScreeningPath m hm U
      (screeningLocationMarkedSteps (ss.map left) (leftHistoryMarks ss marks.1))).operator v := by
  intro b marks
  have hPref : (splitHistoryLast s ss b).1 = realizedHistory m hm v v ss U V marks.1 :=
    congrArg Prod.fst (splitHistoryLast_realizedHistory m hm v v ss s U V u)
  let A := leftFrozenPrefix m hm ss s U b
  let B := physicalScreeningPath m hm U (screeningLocationMarkedSteps (ss.map left) (leftHistoryMarks ss marks.1))
  have hVal (x : UnitTorus) : A.value (v,x) = B.value (v,x) := by
    have h := screeningLocationMarkedSteps_value_eq_realizedHistory m hm (ss.map left)
      U U v (leftHistoryMarks ss marks.1) (fun _ ↦ rfl) x
    rw [← leftHistory_realizedHistory_eq m hm v v ss U V marks.1,← hPref] at h
    exact h.symm
  change A.operator v = B.operator v
  ext f : 1
  apply Lp.ext
  filter_upwards [A.operator_coe v f,B.operator_coe v f] with x hx hx'
  rw [hx,hx',hVal x]

theorem rightFrozenPrefix_operator_eq_actual
    (m : ℝ) (hm : 0 < m) (ss : List PhysicalCoupledLocationStage) (s : PhysicalCoupledLocationStage)
    (U V : ScreeningPotentialSection ℝ) (v : ℝ) (u : HistoryMarks (ss++[s]))
    (hShared : SharedInputs m hm v v (ss++[s]) U V) :
    let b := realizedHistory m hm v v (ss++[s]) U V u
    let marks := splitHistoryMarksLast s ss u
    (rightFrozenPrefix m hm ss s V b).operator v = (physicalScreeningPath m hm V
      (screeningLocationMarkedSteps (ss.map right) (rightHistoryMarks ss marks.1))).operator v := by
  intro b marks
  have hPref : (splitHistoryLast s ss b).1 = realizedHistory m hm v v ss U V marks.1 :=
    congrArg Prod.fst (splitHistoryLast_realizedHistory m hm v v ss s U V u)
  let A := rightFrozenPrefix m hm ss s V b
  let B := physicalScreeningPath m hm V (screeningLocationMarkedSteps (ss.map right) (rightHistoryMarks ss marks.1))
  have hVal (x : UnitTorus) : A.value (v,x) = B.value (v,x) := by
    have h := screeningLocationMarkedSteps_value_eq_realizedHistory m hm (ss.map right)
      V V v (rightHistoryMarks ss marks.1) (fun _ ↦ rfl) x
    rw [← rightHistory_realizedHistory_eq m hm v v ss U V (sharedInputs_prefix m hm v v ss s U V hShared) marks.1,
      ← hPref] at h
    exact h.symm
  change A.operator v = B.operator v
  ext f : 1
  apply Lp.ext
  filter_upwards [A.operator_coe v f,B.operator_coe v f] with x hx hx'
  rw [hx,hx',hVal x]

end PhysicalCoupledLocationStage
end
end FixedMass
