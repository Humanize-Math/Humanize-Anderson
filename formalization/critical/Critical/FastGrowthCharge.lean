import Critical.FastGrowthRate

noncomputable section
namespace Critical.LinearFlow.Meter.Trace
open Set MeasureTheory Filter Topology PAM4D FixedMass Shield.Alarm.Mass
open scoped FixedMass
local instance fastGrowthChargeOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 470000
local notation "I" => Grid 4
variable {s t x y A B : ℝ} {a L : Coordinates.Kinetic}

open Compare
namespace Growth
variable {K q b v d e h R g y' z : ℝ}

structure Clip (K q b d e x y R : ℝ) (a L : Coordinates.Kinetic)
    : Prop extends Row K q b d e (y-x) where
  direction_size : ‖L‖ ≤ 1
  near : Real.sqrt (radiusTime y)+‖a‖ ≤ R
  small : q ≤ R
  bounded : R ≤ 1

namespace Clip
variable (c : Clip K q b d e x y R a L) (hA : Near A)
include c hA

theorem projection (v : ℝ) :
    Near.price A b v x y a L ≤ shape K*units A * q*(q+|v|)*R*(y-x) := by
  have hv := hA.units_nonneg
  have hk := zero_lt_one.trans_le c.large
  have hp := c.pos
  have ht := c.time
  exact (mul_le_mul_of_nonneg_right (mul_le_mul
    (mul_le_mul_of_nonneg_right (c.toRow.charge c.direction_size v) hv)
    c.near (by positivity) (by unfold shape; positivity)) ht).trans_eq (by ring)

theorem increase (v : ℝ) :
    Near.price A b v x y a L + |(2*d*b*v+e*b^2)*(y-x)| ≤
      (q+|v|)*(rise A K*q*(y-x)) := by
  have hv := hA.units_nonneg
  have hk := zero_lt_one.trans_le c.large
  have hp := c.pos
  have ht := c.time
  have he := (c.projection hA v).trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (by unfold shape; positivity) c.bounded) ht)
  exact (add_le_add he (c.toRow.drift v)).trans_eq (by unfold rise; ring)

theorem budget (v : ℝ) :
    Near.price A b v x y a L + localError d e b v (y-x) ≤
      rest A K*q*(q+|v|)*R*(y-x) := by
  have hk := zero_lt_one.trans_le c.large
  have hp := c.pos
  have ht := c.time
  have he := (c.toRow.euler v).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left c.small
      (by unfold error; positivity)) (by positivity)) ht)
  exact (add_le_add (c.projection hA v) he).trans_eq (by unfold rest; ring)

end Clip
end Growth
end Critical.LinearFlow.Meter.Trace
