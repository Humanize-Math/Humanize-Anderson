import Critical.TangentFlowSlot


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextFlowSourceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

theorem d2_swap (X Y : Slot Ω) : d2 μ X Y = d2 μ Y X := by
  rw [d2, d2, pair_swap μ X.tangent, pair_swap μ X.value, add_comm]

theorem d3_tail (X Y Z : Slot Ω) : d3 μ X Y Z = d3 μ X Z Y := by
  rw [d3, d3, triple_tail μ X.tangent, triple_tail μ X.value Y.tangent,
    triple_tail μ X.value Y.value, add_right_comm]

theorem d3_roll (X Y Z : Slot Ω) : d3 μ X Y Z = d3 μ Y Z X := by
  rw [← d3_tail (μ:=μ) Y X Z]
  rw [d3,d3,triple_swap μ X.tangent,triple_swap μ X.value Y.tangent,
    triple_swap μ X.value Y.value,add_comm
      (triple μ Y.value X.tangent Z.value) (triple μ Y.tangent X.value Z.value)]

variable {A : Ω → ℝ} {X Y Z W : ℝ → Slot Ω} {F G J L : I → Slot Ω}

theorem chain_source2 (h : Jet μ a t A X F) (p : Jet μ a t A Y G)
    (q : Jet μ a t A Z J) :
    d2 μ (X t) ((Y t).chain (Z t)) = source2 μ (X t) (Y t) (Z t) := by
  have hp : Guarded A ((Y t).tangent*(Z t).value) := by
    simpa using p.tangent.value.mul q.value.value
  have hq : Guarded A ((Y t).value*(Z t).tangent) := by
    simpa using p.value.value.mul q.tangent.value
  simp only [d2,Slot.chain,source2,pair_add h.value.value hp hq h.mark (by simpa using h.mark)]
  ring

theorem chain_source3 (h : Jet μ a t A X F) (p : Jet μ a t A Y G)
    (q : Jet μ a t A Z J) (r : Jet μ a t A W L) :
    d3 μ (X t) (Y t) ((Z t).chain (W t)) = source3 μ (X t) (Y t) (Z t) (W t) := by
  have hq : Guarded A ((Z t).tangent*(W t).value) := by
    simpa using q.tangent.value.mul r.value.value
  have hr : Guarded A ((Z t).value*(W t).tangent) := by
    simpa using q.value.value.mul r.tangent.value
  simp only [d3,Slot.chain,source3,triple_add h.value.value p.value.value hq hr h.mark
    (by simpa using h.mark) (by simpa using h.mark) (by simpa using h.mark)]
  ring


end Critical.Tangent.Cubic
