import Critical.TangentThirdOff


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextPiecesFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
variable {s t C M r : ℝ}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

variable {μ} {D g H R : ℝ} {S : Slot Ω → Prop}

structure Pieces (μ : Measure Ω) (S : Slot Ω → Prop) (s D g H R : ℝ) : Prop where
  positive : 0 < s
  constant : 0 ≤ D
  coupling : 0 ≤ g
  tangent : 0 ≤ H
  weight : 0 ≤ R
  first  : ∀ X, S X → s*‖avg μ X.value‖ ≤ D*g
  first' : ∀ X, S X → s*‖avg μ X.tangent‖ ≤ D*H*R
  second : ∀ X Y, S X → S Y → ‖pair μ X.value Y.value‖ ≤ D*g^2
  second' : ∀ X Y, S X → S Y → ‖d2 μ X Y‖ ≤ D*g*H*R
  third  : ∀ X Y Z, S X → S Y → S Z → ‖triple μ X.value Y.value Z.value‖ ≤ D*g^3*s
  third' : ∀ X Y Z, S X → S Y → S Z → ‖d3 μ X Y Z‖ ≤ D*g^2*H*R*s
  fourth' : ∀ X Y Z W, S X → S Y → S Z → S W → ‖d4 μ X Y Z W‖ ≤ D*g^3*H*R*s^2

namespace Pieces
variable (h : Pieces μ S s D g H R) {X Y Z W : Slot Ω}
include h

theorem derivative_mean (hx : S X) (hy : S Y) (hz : S Z) (hw : S W) :
    ‖d3 μ X Y Z * avg μ W.value‖ ≤ D^2*g^3*H*R := by
  rw [norm_mul]
  have hs := h.positive
  apply le_of_mul_le_mul_right _ hs
  rw [mul_assoc,mul_comm _ s]
  exact (mul_le_mul (h.third' _ _ _ hx hy hz) (h.first _ hw) (by positivity)
    ((norm_nonneg _).trans (h.third' _ _ _ hx hy hz))).trans_eq (by ring)

theorem mean_derivative (hx : S X) (hy : S Y) (hz : S Z) (hw : S W) :
    ‖triple μ X.value Y.value Z.value * avg μ W.tangent‖ ≤ D^2*g^3*H*R := by
  rw [norm_mul]
  have hs := h.positive
  apply le_of_mul_le_mul_right _ hs
  rw [mul_assoc,mul_comm _ s]
  exact (mul_le_mul (h.third _ _ _ hx hy hz) (h.first' _ hw) (by positivity)
    ((norm_nonneg _).trans (h.third _ _ _ hx hy hz))).trans_eq (by ring)

theorem derivative_pair (hx : S X) (hy : S Y) (hz : S Z) (hw : S W) :
    ‖d2 μ X Y * pair μ Z.value W.value‖ ≤ D^2*g^3*H*R := by
  rw [norm_mul]
  exact (mul_le_mul (h.second' _ _ hx hy) (h.second _ _ hz hw)
    (norm_nonneg _) ((norm_nonneg _).trans (h.second' _ _ hx hy))).trans_eq (by ring)

theorem pair_derivative (hx : S X) (hy : S Y) (hz : S Z) (hw : S W) :
    ‖pair μ X.value Y.value * d2 μ Z W‖ ≤ D^2*g^3*H*R := by
  rw [mul_comm]
  exact h.derivative_pair hz hw hx hy

theorem other (hx : S X) (hy : S Y) (hz : S Z) (hw : S W) :
    ‖ordinary μ X Y Z W - d4 μ X Y Z W‖ ≤ 8*D^2*g^3*H*R := by
  unfold ordinary
  rw [add_sub_right_comm,add_sub_right_comm,add_sub_right_comm,add_sub_right_comm,
    add_sub_right_comm,add_sub_right_comm,add_sub_right_comm,add_sub_right_comm,sub_self,zero_add]
  have add {x y : ℂ} {a b : ℝ} (p : ‖x‖ ≤ a) (q : ‖y‖ ≤ b) :
      ‖x+y‖ ≤ a+b := (norm_add_le _ _).trans (add_le_add p q)
  have h₁ := add (h.derivative_mean hx hy hz hw) (h.mean_derivative hx hy hz hw)
  have h₂ := add (add h₁ (h.derivative_mean hx hy hw hz)) (h.mean_derivative hx hy hw hz)
  have h₃ := add (add h₂ (h.derivative_pair hx hz hy hw)) (h.pair_derivative hx hz hy hw)
  exact (add (add h₃ (h.derivative_pair hx hw hy hz)) (h.pair_derivative hx hw hy hz)).trans_eq
    (by ring)
end Pieces

end Critical.Tangent.Cubic
