import Critical.TransitArcScalarProducts

noncomputable section
namespace Critical.Tangent.Cubic.Feed.Scalar
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 440000
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol} {V : Channels Ω} {Y : ℝ → Channels Ω}
variable {K N σ d e r : ℝ} {x L : Coordinates.Kinetic}
open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos continuum)
open LinearFlow.Meter.Trace
local notation "I" => Grid 4

open Origin
local notation "H" => Origin.root N
variable {b v s : ℝ}

open LinearFlow.Meter (metricSymbol)
open Shield.Alarm.Mass (radius_deriv)
variable {B V₀ : ℝ → ℝ} {β ν : ℝ}


variable {i j m : ℕ}

theorem corner_pos (hn : Wide N) (r t : ℝ) (i : ℕ) : 0 < cornerCost N r t i := by
  have hp := zero_lt_one.trans_le hn.1
  have hh : 0 < H := by linarith only [hn.2.1]
  unfold cornerCost
  positivity

theorem cheaper (hn : Wide N) (hi : i ≤ j) :
    1/(H)^j ≤ 1/(H)^i := by
  have hh : 1 ≤ H := by linarith only [hn.2.1]
  have hp := zero_lt_one.trans_le hh
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hh hi)

theorem corner_le (hn : Wide N) (hi : i ≤ j) (r t : ℝ) :
    cornerCost N r t j ≤ cornerCost N r t i := by
  have hp := zero_lt_one.trans_le hn.1
  exact mul_le_mul_of_nonneg_right (cheaper hn hi) (by positivity)

theorem corner_unit (hn : Wide N) (hi : i+100 ≤ j) (r t : ℝ) :
    1/(H)^j ≤ cornerCost N r t i := by
  have hp := zero_lt_one.trans_le hn.1
  have hh : 0 < H := by linarith only [hn.2.1]
  refine (cheaper hn hi).trans ?_
  rw [pow_add,hundred hp,← one_div_mul_one_div]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.exp_pos _).le) (by positivity)

theorem corner_times (hn : Wide N) (hi : i ≤ j+m) :
    1/(H)^j * cornerCost N r t m ≤ cornerCost N r t i := by
  unfold cornerCost
  rw [← mul_assoc,one_div_mul_one_div,← pow_add]
  exact corner_le hn hi r t

theorem corner_absorb (hn : Wide N) (hi : i+1 ≤ j) {C : ℝ} (hc : C ≤ H) :
    C * cornerCost N r t j ≤ cornerCost N r t i := by
  have hh : 0 < H := by linarith only [hn.2.1]
  refine (mul_le_mul_of_nonneg_right hc (corner_pos hn r t j).le).trans
    ((mul_le_mul_of_nonneg_left (corner_le hn hi r t) hh.le).trans_eq ?_)
  unfold cornerCost
  rw [pow_succ',← mul_assoc]
  field_simp
  ring

theorem corner_product (hn : Wide N) (hi : i ≤ j+m)
    (hb : |b| ≤ 1/(H)^j) (hv : |v| ≤ cornerCost N r t m) :
    |b| * |v| ≤ cornerCost N r t i :=
  (mul_le_mul hb hv (abs_nonneg _) ((abs_nonneg _).trans hb)).trans (corner_times hn hi)

end Critical.Tangent.Cubic.Feed.Scalar
