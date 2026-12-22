import Critical.TangentFlowJump
import Critical.TangentFlowMesh


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextFlowJumpTermsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

open scoped ENNReal
variable {X Y Z R : Slot Ω}

variable {U V : Channels Ω} {J D g H : ℝ}

theorem d3_swap (μ : Measure Ω) (X Y Z : Slot Ω) : d3 μ X Y Z = d3 μ Y X Z := by
  rw [d3,d3,triple_swap μ X.tangent,triple_swap μ X.value Y.tangent,
    triple_swap μ X.value Y.value,add_comm (triple μ Y.value X.tangent Z.value)]

theorem d3_cycle (μ : Measure Ω) (X Y Z : Slot Ω) : d3 μ X Y Z = d3 μ Z X Y := by
  have hh : d3 μ X Y Z = d3 μ X Z Y := by
    rw [d3,d3,triple_tail μ X.tangent,triple_tail μ X.value Y.tangent,
      triple_tail μ X.value Y.value,add_right_comm]
  exact hh.trans (d3_swap _ _ _ _)

/-- The marked slot can be the switch or one of its neighbours.
Only three mixed triples and two mixed pairs have to be estimated. -/
structure JumpTerms (μ : Measure Ω) (U V : Channels Ω) (g H t J : ℝ) : Prop where
  positive : 0 ≤ J
  pair₁ : ‖d2 μ (gapSlot (V 0 0) (U 0 0)) (V 0 0)‖ ≤ J*g^3*H/2
  pair₂ : ‖d2 μ (gapSlot (V 0 0) (U 0 0)) (U 0 0)‖ ≤ J*g^3*H/2
  term₁ : ∀ k, ‖d3 μ (gapSlot (V 0 0) (U 0 0)) (V 0 k) (V k 0)‖ ≤
    J*g^3*H * weight (radiusTime t) k/3
  term₂ : ∀ k, ‖d3 μ (gapSlot (V 0 k) (U 0 k)) (U 0 0) (V k 0)‖ ≤
    J*g^3*H * weight (radiusTime t) k/3
  term₃ : ∀ k, ‖d3 μ (gapSlot (V k 0) (U k 0)) (U 0 0) (U 0 k)‖ ≤
    J*g^3*H * weight (radiusTime t) k/3

theorem JumpTerms.change [IsFiniteMeasure μ] (h : JumpTerms μ U V g H t J)
    (hu : ∀ i j, Admissible μ (U i j)) (hv : ∀ i j, Admissible μ (V i j)) :
    Change μ g H t U V J := by
  have h₀ := h.pair₁
  have hp : 0 ≤ J*g^3*H := by linarith only [(norm_nonneg _).trans h₀]
  refine ⟨h.positive,⟨pos t,hp,fun k => ?_⟩,?_⟩
  · have hh := (norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add (h.term₁ k) (h.term₂ k))) (h.term₃ k))
    rw [(hv 0 0).triple_sub (hu 0 0) (hv 0 k) (hv k 0),
      (hv 0 k).triple_sub (hu 0 k) (hu 0 0) (hv k 0),
      (hv k 0).triple_sub (hu k 0) (hu 0 0) (hu 0 k),
      d3_swap μ (V 0 k),d3_swap μ (U 0 k),← d3_cycle μ (U 0 0) (U 0 k) (V k 0),
      ← d3_cycle μ (U 0 0) (U 0 k) (U k 0),sub_add_sub_cancel,sub_add_sub_cancel] at hh
    exact hh.trans_eq (by ring)
  have hh := (norm_add_le _ _).trans (add_le_add h₀ h.pair₂)
  rw [(hv 0 0).pair_sub (hu 0 0) (hv 0 0),(hv 0 0).pair_sub (hu 0 0) (hu 0 0),
    d2_swap (U 0 0) (V 0 0),sub_add_sub_cancel] at hh
  exact hh.trans_eq (by ring)

end Critical.Tangent.Cubic
