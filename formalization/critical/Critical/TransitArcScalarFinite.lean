import Critical.TransitArcScalarImprove
import Critical.TangentFlowSpaceFormalSlots

noncomputable section
namespace Critical.Tangent.Cubic.Ordered
open PAM4D FixedMass MeasureTheory Modes Filter Topology Set
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {ι : Type} [Fintype ι]
variable {s r y A D : ℝ}
open Shield.Alarm.Mass (radiusTime pos)
open Warm (leg leg_pos)
open Feed (Rising Each relativeJumps)

variable {tick fee : ℕ → ℝ}  {i m : ℕ}
local notation "n" => Fintype.card ι

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}


theorem read_two (X : Fin 2 → Random Ω) :
    uvOrderedCumulant μ X = pair μ (X 0) (X 1) := by
  refine Eq.trans (congrArg (uvOrderedCumulant μ) ?_) (Warm.Formal.ordered_pair (μ:=μ) (X 0) (X 1))
  funext i
  fin_cases i <;> rfl

theorem raw_two (X : Fin 2 → Slot Ω) :
    raw μ X = pair μ (X 0).value (X 1).value :=
  read_two (μ:=μ) (fun i => (X i).value)

theorem linear_two (X : Fin 2 → Slot Ω) :
    linear μ X = d2 μ (X 0) (X 1) := by
  rw [linear,Fin.sum_univ_two]
  simp [markedAt,read_two,d2]

variable [IsProbabilityMeasure μ]

theorem read_three (X : Fin 3 → Random Ω) :
    uvOrderedCumulant μ X = triple μ (X 0) (X 1) (X 2) := by
  refine Eq.trans (congrArg (uvOrderedCumulant μ) ?_) (Warm.Formal.ordered_three (μ:=μ) (X 0) (X 1) (X 2))
  funext i
  fin_cases i <;> rfl

theorem raw_three (X : Fin 3 → Slot Ω) :
    raw μ X = triple μ (X 0).value (X 1).value (X 2).value :=
  read_three (μ:=μ) (fun i => (X i).value)

theorem linear_three (X : Fin 3 → Slot Ω) :
    linear μ X = d3 μ (X 0) (X 1) (X 2) := by
  rw [linear,Fin.sum_univ_three]
  simp [markedAt,read_three,d3]

theorem read_four (X : Fin 4 → Random Ω) :
    uvOrderedCumulant μ X = fourth μ (X 0) (X 1) (X 2) (X 3) := by
  refine Eq.trans (congrArg (uvOrderedCumulant μ) ?_) (Warm.Formal.ordered_four (μ:=μ) (X 0) (X 1) (X 2) (X 3))
  funext i
  fin_cases i <;> rfl

theorem raw_four (X : Fin 4 → Slot Ω) :
    raw μ X = fourth μ (X 0).value (X 1).value (X 2).value (X 3).value :=
  read_four (μ:=μ) (fun i => (X i).value)

theorem linear_four (X : Fin 4 → Slot Ω) :
    linear μ X = d4 μ (X 0) (X 1) (X 2) (X 3) := by
  rw [linear,Fin.sum_univ_four]
  simp [markedAt,read_four,d4]

end Critical.Tangent.Cubic.Ordered
