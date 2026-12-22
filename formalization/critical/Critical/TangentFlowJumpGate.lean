import Critical.TangentFlowJumpMark


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextFlowJumpGateFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

open Shield.Alarm.Mass (green heat connector deriv_green heat_repr multiplier_sum)
local notation "H" => UnitTorusL2
local notation "Op" => UnitTorusOperator
local notation "e" => torusOperatorMode 1

open Shield.Method.Vary (kineticJet kineticJet_repr)
open Shield.Alarm.Mass (green_repr norm_heat heat_cont radius_deriv)
open Trajectory.Body (G kinetic cube)
local notation "State" => Trajectory.Body

variable {U V M L : Ω → Op} {E F : Set Ω} {v : State}

/-! Across a change of safety threshold the signs on the discarded
event are exact. No information about the new derivative is needed
on that event. -/

def beforeMark (a : RealAxis.HeatSymbol) (t : ℝ) (v : State)
    (U M : Ω → Op) (z : Ω) (i j : I) :=
  ⟪wave a U t z (e i),drive a v (M z) t (analytic a U t z) j⟫_ℂ

def jumpSlot (a : RealAxis.HeatSymbol) (t : ℝ) (v : State)
    (U V M L : Ω → Op) (E F : Set Ω) (i j : I) : Slot Ω :=
  ⟨fun z => -⟪wave a V t z (e i),(V z - U z) (wave a U t z (e j))⟫_ℂ,
   fun z => F.indicator (fun x => markChange a t v U V M L x i j) z -
     (E \ F).indicator (fun x => beforeMark a t v U M x i j) z⟩

theorem Active.gap_jump (h : Active a t U) (p : Active a t V) (hs : F ⊆ E)
    (M L : Ω → Op) (v : State) (i j : I) :
    gapSlot (readings a V v F L t i j) (readings a U v E M t i j) =
      jumpSlot a t v U V M L E F i j := by
  have he {x y : Slot Ω} (h₁ : x.value = y.value) (h₂ : x.tangent = y.tangent) :
      x = y := by cases x;cases y;congr
  apply he
  · exact funext fun z => h.difference p z _ _
  funext z
  change marked a t (analytic a V t z) (tested a v F L (analytic a V) t z) i j -
    marked a t (analytic a U t z) (tested a v E M (analytic a U) t z) i j = _
  unfold marked tested jumpSlot
  by_cases hf : z ∈ F
  · simp only [Set.indicator_of_mem hf,Set.indicator_of_mem (hs hf),
      Set.indicator_of_not_mem (show z ∉ E \ F from fun hz => hz.2 hf),sub_zero]
    exact h.mark_change p z i j
  by_cases hz : z ∈ E
  · simp only [Set.indicator_of_not_mem hf,Set.indicator_of_mem hz,inner_zero_right,
      Set.indicator_of_mem (show z ∈ E \ F from ⟨hz,hf⟩)]
    rfl
  simp [hf,hz,Set.indicator]

omit [MeasurableSpace Ω] in
theorem jumpSlot_local {i j : I} {z : Ω} (hf : z ∈ F)
    (h₁ : (V z-U z) (wave a U t z (e j)) = 0)
    (h₂ : (V z-U z) (pushed a U t v (M z) z j) = 0)
    (h₃ : (L z-M z) (wave a U t z (e j)) = 0) :
    (jumpSlot a t v U V M L E F i j).value z = 0 ∧
    (jumpSlot a t v U V M L E F i j).tangent z = 0 := by
  simp only [jumpSlot,markChange,Set.indicator_of_mem hf,
    Set.indicator_of_not_mem (show z ∉ E \ F from fun hz => hz.2 hf),
    h₁,h₂,h₃,inner_zero_right,neg_zero,sub_zero]
  exact ⟨trivial,trivial⟩

end Critical.Tangent.Cubic
