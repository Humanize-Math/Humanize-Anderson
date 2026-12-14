import FixedMass.PhysicalCoupledFinalHistory
import FixedMass.PhysicalFrozenInsertedStage

/-! The three real operators in the Poisson comparison are the actual
candidate-only operators reconstructed from one common history and
its final mark table. -/

open Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal FixedMass InnerProductSpace NNReal

noncomputable section
namespace FixedMass
namespace PhysicalCoupledLocationStage

set_option maxHeartbeats 1300000 in
theorem candidateOnlyOperators_eq_frozen_realized
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (m : ℝ) (hm : 0 < m) (p : Ω) (q : Ξ)
    (ss : List PhysicalCoupledLocationStage) (s : PhysicalCoupledLocationStage)
    (U : ScreeningPotentialSection Ω) (V : ScreeningPotentialSection Ξ)
    (hS : SharedInputs m hm p q (ss++[s]) U V) (u : HistoryMarks (ss++[s])) (x : UnitTorus) :
    let v := splitHistoryMarksLast s ss u
    let b := realizedHistory m hm p q ss U V v.1
    let Uact := physicalScreeningPath m hm U (screeningLocationMarkedSteps (ss.map left) (leftHistoryMarks ss v.1))
    let Vact := physicalScreeningPath m hm V (screeningLocationMarkedSteps (ss.map right) (rightHistoryMarks ss v.1))
    let U' := physicalScreeningPath m hm U (screeningLocationHistorySteps (ss.map left) (leftHistory ss b))
    let V' := physicalScreeningPath m hm V (screeningLocationHistorySteps (ss.map right) (rightHistory ss b))
    let d := s.pattern m hm U' V' p q v.2
    let w := s.left.marked (Fin.addCases v.2.1.1 v.2.2)
    let w' := s.right.marked (Fin.addCases v.2.1.2 v.2.2)
    let h := s.left.marked (s.left.forcedMarks (Fin.addCases d.1.1 d.2))
    let h' := s.right.marked (s.right.forcedMarks (Fin.addCases d.1.2 d.2))
    (physicalCandidateOnlyScreening m hm s.radius Uact).operator (p,w) =
        (physicalCandidateOnlyScreening m hm s.radius U').operator (p,h) ∧
      (physicalCandidateOnlyScreening m hm s.radius Vact).operator (q,w') =
        (physicalCandidateOnlyScreening m hm s.radius V').operator (q,h') ∧
      (physicalCandidateOnlyScreening m hm s.radius Vact).operator (q,insertCandidate (x,(-1 : ℝ)) w') =
        (physicalCandidateOnlyScreening m hm s.radius V').operator (q,insertCandidate (x,(-1 : ℝ)) h') := by
  intro v b Uact Vact U' V' d w w' h h'
  have hL (y : UnitTorus) : Uact.value (p,y) = U'.value (p,y) := by
    have h₀ := screeningLocationMarkedSteps_value_eq_realizedHistory m hm (ss.map left)
      U U p (leftHistoryMarks ss v.1) (fun _ ↦ rfl) y
    rw [← leftHistory_realizedHistory_eq m hm p q ss U V v.1] at h₀
    exact h₀
  have hR (y : UnitTorus) : Vact.value (q,y) = V'.value (q,y) := by
    have h₀ := screeningLocationMarkedSteps_value_eq_realizedHistory m hm (ss.map right)
      V V q (rightHistoryMarks ss v.1) (fun _ ↦ rfl) y
    rw [← rightHistory_realizedHistory_eq m hm p q ss U V
      (sharedInputs_prefix m hm p q ss s U V hS) v.1] at h₀
    exact h₀
  have hCommon (i : Fin s.commonCount) : screeningEnergy m hm s.radius U' p (s.commonCentre i) =
      screeningEnergy m hm s.radius V' q (s.commonCentre i) :=
    sharedInputs_last_after_frozen_prefix m hm p q ss s U V hS b i
  have hStageLeft :
      s.left.activePattern m hm U' p (Fin.addCases v.2.1.1 v.2.2) = Fin.addCases d.1.1 d.2 := by
    funext i
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;>
      simp only [ScreeningLocationStage.activePattern,left,leftPrivate,common,pattern,d,
        Fin.addCases_left,Fin.addCases_right]
  have hStageRight :
      s.right.activePattern m hm V' q (Fin.addCases v.2.1.2 v.2.2) = Fin.addCases d.1.2 d.2 := by
    funext i
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;>
      simp only [ScreeningLocationStage.activePattern,right,rightPrivate,common,pattern,d,
        Fin.addCases_left,Fin.addCases_right,hCommon]
  have hL' := physicalCandidateOnlyScreening_operator_eq_realized m hm s.left Uact U' p
    (Fin.addCases v.2.1.1 v.2.2) hL
  have hR' := physicalCandidateOnlyScreening_operator_eq_realized m hm s.right Vact V' q
    (Fin.addCases v.2.1.2 v.2.2) hR
  have hIns := physicalCandidateOnlyScreening_insert_operator_eq_realized m hm s.right Vact V' q
    (Fin.addCases v.2.1.2 v.2.2) x hR
  dsimp only at hL' hR' hIns
  rw [hStageLeft] at hL'
  rw [hStageRight] at hR' hIns
  exact ⟨hL',hR',hIns⟩

end PhysicalCoupledLocationStage
end FixedMass
