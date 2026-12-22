import Critical.TangentFlowWarmEnorm
import Critical.TangentFlowWarmProbe


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextFlowWarmPayFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

namespace Warm
open scoped ENNReal ContinuousMap
local notation "ν" => Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus)

namespace Line
variable [IsFiniteMeasure μ] {X Y Z R : Tap → Slot Ω}
  (h : Line μ X) (k : Line μ Y) (l : Line μ Z) (m : Line μ R)
include h k

theorem couple (i j : Fr) :
    ‖d2 μ (X (tone i)) (Y (tone j))‖ₑ ≤ size₂ (fun a b => d2 μ (X a) (Y b)) := by
  refine pay₂ (fun b => h.mark₂ (k.evaluate b)) (fun a => ?_) i j
  simp_rw [d2_swap (X a)]
  exact k.mark₂ (h.evaluate a)

theorem ordinary₂ (i j : Fr) :
    ‖pair μ (X (tone i)).value (Y (tone j)).value‖ₑ ≤
      size₂ (fun a b => pair μ (X a).value (Y b).value) := by
  have hh {V W : Tap → Slot Ω} (hv : Line μ V) (hw : Line μ W) (b : Tap) :
      Represent (E:=Fiber) (fun a => pair μ (V a).value (W b).value) :=
    hv.top.two_rep le_top (((hw.evaluate b).bounded).mono_exponent
      (show (1:ℝ≥0∞) ≤ ∞ from le_top))
  refine pay₂ (fun b => hh h k b) (fun a => ?_) i j
  simp_rw [pair_swap μ (X a).value]
  exact hh k h a

include l in
theorem triplet (i j k' : Fr) :
    ‖d3 μ (X (tone i)) (Y (tone j)) (Z (tone k'))‖ₑ ≤
      size₃ (fun a b c => d3 μ (X a) (Y b) (Z c)) := by
  refine pay₃ (fun b c => h.mark₃ (k.evaluate b) (l.evaluate c))
    (fun a c => ?_) (fun a b => ?_) i j k'
  · simp_rw [d3_swap μ (X a)]
    exact k.mark₃ (h.evaluate a) (l.evaluate c)
  simp_rw [d3_cycle μ (X a) (Y b)]
  exact l.mark₃ (h.evaluate a) (k.evaluate b)

include l in
theorem ordinary₃ (i j k' : Fr) :
    ‖triple μ (X (tone i)).value (Y (tone j)).value (Z (tone k')).value‖ₑ ≤
      size₃ (fun a b c => triple μ (X a).value (Y b).value (Z c).value) := by
  have hh {V W U : Tap → Slot Ω} (hv : Line μ V) (hw : Line μ W) (hu : Line μ U)
      (b c : Tap) :
      Represent (E:=Fiber) (fun a => triple μ (V a).value (W b).value (U c).value) :=
    hv.top.three_rep le_top (((hw.evaluate b).bounded).mono_exponent
      (show (1:ℝ≥0∞) ≤ ∞ from le_top)) (hu.evaluate c).bounded
  refine pay₃ (fun b c => hh h k l b c) (fun a c => ?_) (fun a b => ?_) i j k'
  · simp_rw [triple_swap μ (X a).value]
    exact hh k h l a c
  simp_rw [triple_tail μ (X a).value (Y b).value,triple_swap μ (X a).value]
  exact hh l h k a b

include l m in
theorem quartet (i j k' r : Fr) :
    ‖d4 μ (X (tone i)) (Y (tone j)) (Z (tone k')) (R (tone r))‖ₑ ≤
      size₄ (fun a b c d => d4 μ (X a) (Y b) (Z c) (R d)) := by
  refine pay₄ (fun b c d => h.mark₄ (k.evaluate b) (l.evaluate c) (m.evaluate d))
    (fun a c d => ?_) (fun a b d => ?_) (fun a b c => ?_) i j k' r
  · simp_rw [d4_swap (X a)]
    exact k.mark₄ (h.evaluate a) (l.evaluate c) (m.evaluate d)
  · simp_rw [d4_rotate (X a) (Y b) _ (R d),d4_rotate (R d) (X a) (Y b)]
    exact l.mark₄ (m.evaluate d) (h.evaluate a) (k.evaluate b)
  simp_rw [d4_rotate (X a) (Y b) (Z c)]
  exact m.mark₄ (h.evaluate a) (k.evaluate b) (l.evaluate c)
end Line

end Warm

end Critical.Tangent.Cubic
