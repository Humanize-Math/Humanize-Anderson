import Critical.TransitArcScalarConnectors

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


open Warm (leg shade)

theorem heat_square (a : RealAxis.HeatSymbol) (t : ℝ) (k : I) :
    let s := radiusTime t
    ‖coeff a t k‖ ≤ 2*s*shade s k^2 := by
  intro s
  rw [coeff,Complex.norm_real,Real.norm_of_nonneg (multiplier_pos _ _ _).le,multiplier]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg zero_le_two (pos t).le)
  rw [freeHeatSymbol,shade,leg,← Real.exp_nat_mul,← Real.exp_nat_mul,Real.exp_le_exp]
  have he : 1 + frequency k ≤ 2 * a.ω k := a.lower k
  have hh : frequency k/8 ≤ a.ω k := by linarith only [he,a.pos k]
  unfold s
  push_cast
  linarith only [mul_le_mul_of_nonneg_left hh (pos t).le]

theorem apply_shade_square {C : ℝ} {w : ℂ} {k : I}
    (h : shade (radiusTime t) k^2 * (radiusTime t * ‖w‖) ≤ C)
    (a : RealAxis.HeatSymbol) : ‖coeff a t k * w‖ ≤ 2*C := by
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_right (heat_square a t k) (norm_nonneg _)).trans ?_
  linarith only [h]

end Critical.Tangent.Cubic.Feed.Scalar
