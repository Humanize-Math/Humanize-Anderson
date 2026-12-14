import FixedMass.PhysicalNonlinearPathGap
import FixedMass.RareRayleighScreeningPath
import FixedMass.PhysicalContinuationTails
import FixedMass.PhysicalOrdinaryScheduleStep

/-! The selected observation uses the true pre-modification potential,
and the differences of its earlier prefixes are the actual jumps. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal InnerProductSpace FixedMass Topology

noncomputable section
namespace FixedMass

local instance rareMarkedPhysicalHistoryUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem physicalScreeningOnSchedulePrefix_operator_sub_next {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (m : ℝ) (hm : 0 < m) (U : ScreeningPotentialSection Ω) (q : Fin n → ScreeningRadius)
    (i : Fin n) (p : Ω × (Fin n → UnitTorusCandidate)) :
    (physicalScreeningOnSchedulePrefix m hm U q (Nat.le_of_lt i.isLt)).operator p -
      (physicalScreeningOnSchedulePrefix m hm U q i.isLt).operator p =
      (physicalScreeningLastJumpSection m hm U (physicalStagePrefix q i)).operator (screeningPrefixView i.isLt p) := by
  rw [physicalScreeningOnSchedulePrefix_operator,physicalScreeningOnSchedulePrefix_operator,
    physicalScreeningPrefixOperator_pre,physicalScreeningPrefixOperator_post]
  exact physicalScreeningPrefixSection_operator_sub_final m hm U (physicalStagePrefix q i) _


end FixedMass
