import Critical.AlarmScaleConnector

/-! User-specified heat time on each external leg. The unused part of
the original eighth-time semigroup stays in the internal connector. -/
noncomputable section
namespace Critical.Shield
class PrefixWidth where
  σ : ℝ
  pos : 0 < σ
  bound : σ ≤ 1/16

variable [ζ₀ : PrefixWidth]
local notation "σₕ" => ζ₀.σ

namespace Alarm.Mass.Force
open MeasureTheory PAM4D FixedMass ShortTest
open scoped FixedMass ComplexConjugate InnerProductSpace
local instance shortClockFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 420000

def spare : ℝ := 1/8-σₕ

theorem spare_pos : 0 < spare := by
  unfold spare
  linarith only [ζ₀.bound]

theorem spare_bound : spare ≤ 1/8 := sub_le_self _ ζ₀.pos.le

theorem short_time (x : ℝ) : 0 < σₕ * radiusTime x := mul_pos ζ₀.pos (pos x)
theorem spare_time (x : ℝ) : 0 < spare * radiusTime x := mul_pos spare_pos (pos x)
theorem short_mono {x y : ℝ} (h : x < y) :
    σₕ * radiusTime x < σₕ * radiusTime y := by
  unfold radiusTime
  exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ (Real.exp_lt_exp.mpr h)
    (Real.exp_pos _).le (by decide)) ζ₀.pos

theorem short_unit {x : ℝ} (h : radiusTime x ≤ 1) : 4 * (σₕ * radiusTime x) ≤ 1 := by
  have he := mul_le_mul_of_nonneg_left h ζ₀.pos.le
  linarith only [he,ζ₀.bound]

theorem join_times (x : ℝ) (i : Foot) :
    wave (add_pos (short_time x) (spare_time x)) i = wave (eighth x) i := by
  have he : σₕ * radiusTime x + spare * radiusTime x = radiusTime x/8 := by unfold spare; ring
  have hw {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (h : s = t) : wave hs i = wave ht i := by
    subst t
    rfl
  exact hw _ _ he

end Alarm.Mass.Force
end Critical.Shield
