import Critical.TangentFlowSpaceHolder


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextFlowSpaceSingleFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 650000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

namespace Warm
set_option synthInstance.maxSize 1024
open ProbabilityTheory
open scoped NNReal
local notation "χ" => compactTorusCharacter 1

local notation "ν" => Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus)
variable {s : ℝ} {Q : Measure UnitTorus}
local instance ovSpaceSingleProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
variable {r d b C A B g H : ℝ} {n : ℕ} {u : ℂ}
open scoped ENNReal

open Even Moments

/-- Each slot uses a fourth moment and exactly one derivative is taken. -/
structure Single (μ : Measure Ω) (X : Slot Ω) (s g H A : ℝ) : Prop where
  value : Capped μ 4 X.value (A*g/s^3)
  tangent : Capped μ 4 X.tangent (A*H/s^3)

variable [IsProbabilityMeasure μ] {X Y Z W : Slot Ω} {D : ℝ}

theorem Single.two (h : Single μ X s g H A) (k : Single μ Y s g H B) :
    ‖d2 μ X Y‖ ≤ 4*A*B*g*H/s^6 := by
  refine (norm_add_le _ _).trans ((add_le_add
    (pair_le (limit h.tangent (by decide)) (limit k.value (by decide)))
    (pair_le (limit h.value (by decide)) (limit k.tangent (by decide)))).trans_eq ?_)
  ring

theorem Single.three (h : Single μ X s g H A) (k : Single μ Y s g H B)
    (l : Single μ Z s g H C) :
    ‖d3 μ X Y Z‖ ≤ 18*A*B*C*g^2*H/s^9 := by
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add (triple4 h.tangent k.value l.value) (triple4 h.value k.tangent l.value)))
    (triple4 h.value k.value l.tangent)).trans_eq ?_)
  ring

theorem Single.four (h : Single μ X s g H A) (k : Single μ Y s g H B)
    (l : Single μ Z s g H C) (m : Single μ W s g H D) :
    ‖d4 μ X Y Z W‖ ≤ 104*A*B*C*D*g^3*H/s^12 := by
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans
      (add_le_add (four_le h.tangent k.value l.value m.value)
        (four_le h.value k.tangent l.value m.value)))
      (four_le h.value k.value l.tangent m.value)))
    (four_le h.value k.value l.value m.tangent)).trans_eq ?_)
  ring

theorem Single.ordinary₂ (h : Single μ X s g H A) (k : Single μ Y s g H B) :
    ‖pair μ X.value Y.value‖ ≤ 2*A*B*g^2/s^6 := by
  exact (pair_le (limit h.value (by decide)) (limit k.value (by decide))).trans_eq (by ring)

theorem Single.ordinary₃ (h : Single μ X s g H A) (k : Single μ Y s g H B)
    (l : Single μ Z s g H C) :
    ‖triple μ X.value Y.value Z.value‖ ≤ 6*A*B*C*g^3/s^9 :=
  (triple4 h.value k.value l.value).trans_eq (by ring)

def Strip (μ : Measure Ω) (U : Tap → Slot Ω) (s g H A : ℝ) : Prop :=
  ∀ p : Ends, Single μ (U (sample p)) s g H A

end Warm

end Critical.Tangent.Cubic
