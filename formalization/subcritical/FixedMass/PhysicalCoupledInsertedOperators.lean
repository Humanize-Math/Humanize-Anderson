import FixedMass.PhysicalCoupledLocalOperators
import FixedMass.PhysicalInsertedExterior
import FixedMass.PhysicalFrozenInsertedStage

/-! Inserting a forced active centre on the replacement side preserves the
literal cutoff agreement of both actual frozen histories. -/

open Function MeasureTheory PAM4D Set
open scoped BigOperators ContinuousMap FixedMass InnerProductSpace

namespace FixedMass
noncomputable section

local instance physicalCoupledInsertedOperators_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

namespace PhysicalCoupledLocationStage

theorem physicalCandidateOnlyScreening_coupled_inserted_eq_after_cutoff
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (m : ℝ) (hm : 0 < m) (p : Ω) (q : Ξ) (z : UnitTorus)
    (ss : List PhysicalCoupledLocationStage) (R : ℝ)
    (U : ScreeningPotentialSection Ω) (V : ScreeningPotentialSection Ξ)
    (hLoc : LocationCondition z ss R)
    (hU : ∀ x : UnitTorus, R < dist x z → U.value (p,x) = V.value (q,x))
    (b : History ss) (s : PhysicalCoupledLocationStage) (b' : s.Pattern) (S : ℝ)
    (hLeft : ∀ i, dist (s.leftCentre i) z ≤ S) (hRight : ∀ i, dist (s.rightCentre i) z ≤ S)
    (x : UnitTorus) (χ : C(UnitTorus, ℂ))
    (hχ : ∀ y : UnitTorus, χ y ≠ 0 →
      max (exteriorRadius ss R) (S+2*s.radius.width) < dist y z)
    (hInsert : ∀ y ∈ Metric.closedBall x (2*s.radius.width), χ y = 0)
    (u : UnitTorusL2) :
    let U' := physicalScreeningPath m hm U (screeningLocationHistorySteps (ss.map left) (leftHistory ss b))
    let V' := physicalScreeningPath m hm V (screeningLocationHistorySteps (ss.map right) (rightHistory ss b))
    let w := s.left.marked (s.left.forcedMarks (Fin.addCases b'.1.1 b'.2))
    let s' := s.right.withInsertedCentre x
    let w' := s'.marked (s'.forcedMarks (Fin.cons true (Fin.addCases b'.1.2 b'.2)))
    (physicalCandidateOnlyScreening m hm s.radius U').operator (p,w) (torusMultiplication χ u) =
      (physicalCandidateOnlyScreening m hm s.radius V').operator (q,w') (torusMultiplication χ u) := by
  intro U' V' w s' w'
  have h := physicalCandidateOnlyScreening_coupled_operator_eq_after_cutoff
    m hm p q z ss R U V hLoc hU b s b' S hLeft hRight χ hχ u
  dsimp only at h
  refine h.trans ?_
  rw [show w' = insertCandidate (x,(-1 : ℝ))
    (s.right.marked (s.right.forcedMarks (Fin.addCases b'.1.2 b'.2))) from
      s.right.marked_forced_withInsertedCentre x _]
  exact (physicalCandidateOnlyScreening_insert_operator_eq_after_cutoff
    m hm s.radius V' q _ x χ hInsert u).symm

end PhysicalCoupledLocationStage
end
end FixedMass
