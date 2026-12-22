import Critical.TangentFlowSpaceFormal


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextFlowSpaceFormalSlotsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 650000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

namespace Warm
set_option synthInstance.maxSize 1024
open ProbabilityTheory
open scoped NNReal

namespace Formal
open scoped Classical
open Function
open Shield.Alarm.Mass.Force
variable [IsProbabilityMeasure μ] (X Y Z W : Random Ω)

omit [IsProbabilityMeasure μ] in
theorem ordered_pair : uvOrderedCumulant μ ![X,Y] = pair μ X Y := by
  rw [uvOrderedCumulant_two]
  rfl

theorem ordered_three : uvOrderedCumulant μ ![X,Y,Z] = triple μ X Y Z := by
  let f := ![Z,Z]
  have he := Formal.split (μ:=μ) f X Y 0
  rw [show (fun a b : Fin 2 => Classical.propDecidable (a = b)) =
    (inferInstance : DecidableEq (Fin 2)) from Subsingleton.elim _ _] at he
  rw [orderedCumulantSplitSource_fin_two,uvOrderedCumulant_two] at he
  change pair μ (X*Y) Z = uvOrderedCumulant μ ![X,Y,Z] +
    avg μ X * uvOrderedCumulant μ ![Y,Z] + uvOrderedCumulant μ ![X,Z]*avg μ Y at he
  rw [ordered_pair,ordered_pair,pair_swap,pair_product,
    triple_swap μ Z X Y,triple_tail μ X Z Y,pair_swap μ Z X,pair_swap μ Z Y] at he
  linear_combination -he

theorem ordered_four : uvOrderedCumulant μ ![X,Y,Z,W] = fourth μ X Y Z W := by
  let f := ![Z,Z,W]
  have he := Formal.split (μ:=μ) f X Y 0
  have hi : update f 0 (X*Y) = ![X*Y,Z,W] := by
    funext j
    fin_cases j <;> rfl
  rw [show (fun a b : Fin 3 => Classical.propDecidable (a = b)) =
    (inferInstance : DecidableEq (Fin 3)) from Subsingleton.elim _ _] at he
  rw [hi,orderedCumulantSplitSource_fin_three] at he
  change uvOrderedCumulant μ ![X*Y,Z,W] = uvOrderedCumulant μ ![X,Y,Z,W] +
    avg μ X * uvOrderedCumulant μ ![Y,Z,W] + uvOrderedCumulant μ ![X,Z,W]*avg μ Y +
    uvOrderedCumulant μ ![X,Z]*uvOrderedCumulant μ ![Y,W] +
    uvOrderedCumulant μ ![X,W]*uvOrderedCumulant μ ![Y,Z] at he
  simp only [ordered_three,ordered_pair] at he
  rw [triple_swap μ (X*Y),triple_tail μ Z (X*Y),triple_product,
    four_mid Z W X Y,four_first Z X W Y,four_last X Z W Y,four_mid X Z Y W,
    triple_tail μ Z W X,triple_swap μ Z X W,
    triple_tail μ Z W Y,triple_swap μ Z Y W,
    pair_swap μ Z X,pair_swap μ W Y,pair_swap μ Z Y,pair_swap μ W X] at he
  linear_combination -he

end Formal

end Warm

end Critical.Tangent.Cubic
