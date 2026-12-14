import FixedMass.PhysicalCoupledHistoryMarks

/-! The two marginal histories of each realized table are exactly the
physical histories obtained from their respective raw marks. -/

open Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal FixedMass InnerProductSpace NNReal

noncomputable section
namespace FixedMass
namespace PhysicalCoupledLocationStage

def leftHistoryMarks : (ss : List PhysicalCoupledLocationStage) → HistoryMarks ss →
    ScreeningLocationMarks (ss.map left)
  | [],_ => ()
  | _::ss,u => (Fin.addCases u.1.1.1 u.1.2,leftHistoryMarks ss u.2)

def rightHistoryMarks : (ss : List PhysicalCoupledLocationStage) → HistoryMarks ss →
    ScreeningLocationMarks (ss.map right)
  | [],_ => ()
  | _::ss,u => (Fin.addCases u.1.1.2 u.1.2,rightHistoryMarks ss u.2)

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]

private theorem activationPattern_left (s : PhysicalCoupledLocationStage)
    (m : ℝ) (hm : 0 < m) (p : Ω) (q : Ξ)
    (U : ScreeningPotentialSection Ω) (V : ScreeningPotentialSection Ξ) (u : s.Marks) :
    s.left.activePattern m hm U p (Fin.addCases u.1.1 u.2) =
      Fin.addCases (s.pattern m hm U V p q u).1.1 (s.pattern m hm U V p q u).2 := by
  funext i
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;>
    simp only [ScreeningLocationStage.activePattern,left,leftPrivate,common,pattern,
      Fin.addCases_left,Fin.addCases_right]

private theorem activationPattern_right (s : PhysicalCoupledLocationStage)
    (m : ℝ) (hm : 0 < m) (p : Ω) (q : Ξ)
    (U : ScreeningPotentialSection Ω) (V : ScreeningPotentialSection Ξ) (u : s.Marks)
    (h : ∀ i, screeningEnergy m hm s.radius U p (s.commonCentre i) =
      screeningEnergy m hm s.radius V q (s.commonCentre i)) :
    s.right.activePattern m hm V q (Fin.addCases u.1.2 u.2) =
      Fin.addCases (s.pattern m hm U V p q u).1.2 (s.pattern m hm U V p q u).2 := by
  funext i
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;>
    simp only [ScreeningLocationStage.activePattern,right,rightPrivate,common,pattern,
      Fin.addCases_left,Fin.addCases_right,h]

theorem leftHistory_realizedHistory_eq (m : ℝ) (hm : 0 < m) (p : Ω) (q : Ξ)
    (ss : List PhysicalCoupledLocationStage) (U : ScreeningPotentialSection Ω)
    (V : ScreeningPotentialSection Ξ) (u : HistoryMarks ss) :
    leftHistory ss (realizedHistory m hm p q ss U V u) =
      realizedScreeningLocationHistory m hm p (ss.map left) U (leftHistoryMarks ss u) := by
  induction ss generalizing U V with
  | nil => rfl
  | cons s ss ih =>
      let b := s.pattern m hm U V p q u.1
      let U' := U.advanceFixedPattern m hm s.left (Fin.addCases b.1.1 b.2)
      let V' := V.advanceFixedPattern m hm s.right (Fin.addCases b.1.2 b.2)
      change (Fin.addCases b.1.1 b.2,leftHistory ss (realizedHistory m hm p q ss U' V' u.2)) =
        (s.left.activePattern m hm U p (Fin.addCases u.1.1.1 u.1.2),
          realizedScreeningLocationHistory m hm p (ss.map left)
            (U.advanceFixedPattern m hm s.left
              (s.left.activePattern m hm U p (Fin.addCases u.1.1.1 u.1.2))) (leftHistoryMarks ss u.2))
      rw [activationPattern_left s m hm p q U V u.1]
      exact Prod.ext rfl (ih U' V' u.2)

theorem rightHistory_realizedHistory_eq (m : ℝ) (hm : 0 < m) (p : Ω) (q : Ξ)
    (ss : List PhysicalCoupledLocationStage) (U : ScreeningPotentialSection Ω)
    (V : ScreeningPotentialSection Ξ) (hS : SharedInputs m hm p q ss U V) (u : HistoryMarks ss) :
    rightHistory ss (realizedHistory m hm p q ss U V u) =
      realizedScreeningLocationHistory m hm q (ss.map right) V (rightHistoryMarks ss u) := by
  induction ss generalizing U V with
  | nil => rfl
  | cons s ss ih =>
      let b := s.pattern m hm U V p q u.1
      let U' := U.advanceFixedPattern m hm s.left (Fin.addCases b.1.1 b.2)
      let V' := V.advanceFixedPattern m hm s.right (Fin.addCases b.1.2 b.2)
      change (Fin.addCases b.1.2 b.2,rightHistory ss (realizedHistory m hm p q ss U' V' u.2)) =
        (s.right.activePattern m hm V q (Fin.addCases u.1.1.2 u.1.2),
          realizedScreeningLocationHistory m hm q (ss.map right)
            (V.advanceFixedPattern m hm s.right
              (s.right.activePattern m hm V q (Fin.addCases u.1.1.2 u.1.2))) (rightHistoryMarks ss u.2))
      rw [activationPattern_right s m hm p q U V u.1 hS.1]
      exact Prod.ext rfl (ih U' V' (hS.2 b) u.2)

/-- The two fixed histories give the actual screened prefix operators
of the same realization of the coupled marks. -/
theorem operator_eq_realized_marginal_histories (m : ℝ) (hm : 0 < m) (p : Ω) (q : Ξ)
    (ss : List PhysicalCoupledLocationStage) (U : ScreeningPotentialSection Ω)
    (V : ScreeningPotentialSection Ξ) (hS : SharedInputs m hm p q ss U V) (u : HistoryMarks ss) :
    let b := realizedHistory m hm p q ss U V u
    (physicalScreeningPath m hm U (screeningLocationMarkedSteps (ss.map left) (leftHistoryMarks ss u))).operator p =
      (physicalScreeningPath m hm U (screeningLocationHistorySteps (ss.map left) (leftHistory ss b))).operator p ∧
    (physicalScreeningPath m hm V (screeningLocationMarkedSteps (ss.map right) (rightHistoryMarks ss u))).operator q =
      (physicalScreeningPath m hm V (screeningLocationHistorySteps (ss.map right) (rightHistory ss b))).operator q := by
  intro b
  constructor
  · rw [show leftHistory ss b = _ from leftHistory_realizedHistory_eq m hm p q ss U V u]
    exact screeningLocationMarkedSteps_operator_eq_realizedHistory m hm (ss.map left) U p (leftHistoryMarks ss u)
  · rw [show rightHistory ss b = _ from rightHistory_realizedHistory_eq m hm p q ss U V hS u]
    exact screeningLocationMarkedSteps_operator_eq_realizedHistory m hm (ss.map right) V q (rightHistoryMarks ss u)

end PhysicalCoupledLocationStage
end FixedMass
