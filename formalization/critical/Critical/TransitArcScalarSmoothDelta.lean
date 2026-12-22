import Critical.TransitArcScalarForce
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


open Warm (leg shade shade_pos shade_le smooth at_origin)
open LinearFlow.Meter (symbol_cost)

theorem shade_formula (s : ℝ) (k : I) : shade s k = Real.exp (-(s*frequency k)/16) := by
  rw [shade,leg,← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem shade_anti {u : ℝ} (h : s ≤ u) (k : I) : shade u k ≤ shade s k := by
  rw [shade_formula,shade_formula,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ frequency k from squareSum_nonneg _)]

theorem shade_poly (hs : 0 ≤ s) (k : I) :
    shade s k*(s*frequency k) ≤ 16 ∧ shade s k*(s*frequency k)^2 ≤ 1024 := by
  let x := s*frequency k
  have hx : 0 ≤ x := mul_nonneg hs (squareSum_nonneg _)
  rw [shade_formula,neg_div,Real.exp_neg,inv_mul_eq_div,inv_mul_eq_div]
  constructor
  · rw [div_le_iff₀ (Real.exp_pos _)]
    change x ≤ 16 * Real.exp (x/16)
    linarith only [Real.add_one_le_exp (x/16)]
  rw [div_le_iff₀ (Real.exp_pos _)]
  have he : x ≤ 32*Real.exp (x/32) := by linarith only [Real.add_one_le_exp (x/32)]
  refine (pow_le_pow_left₀ hx he 2).trans_eq ?_
  rw [mul_pow,← Real.exp_nat_mul]
  push_cast
  change _ = 1024*Real.exp (x/16)
  rw [show (2:ℝ)*(x/32) = x/16 by ring]
  norm_num

theorem shade_loss (_hs : 0 ≤ s) (k : I) : 1 - shade s k ≤ s*frequency k/16 := by
  rw [shade_formula]
  linarith only [Real.add_one_le_exp (-(s*frequency k)/16)]

theorem smooth_shade (s : ℝ) (f : I → ℝ) (k : I) :
    smooth s f k = shade s k * f k := by
  rw [smooth,shade_formula]
  congr 2
  ring

theorem smooth_delta {f : I → ℝ} {D : ℝ}
    (hs : 0 ≤ s) (h : Cubic.Variation (smooth s f) s s D) (k : I) :
    shade s k * |f k - f 0| ≤ s*D*(1+frequency k)^2 + 5*D*frequency k := by
  let P := Match.project (smooth s f)
  have he : |smooth s f k - smooth s f 0 - (-metricSymbol P k)| ≤ s*D*(1+frequency k)^2 :=
    h.fourth.test k
  have hf : 0 ≤ frequency k := squareSum_nonneg _
  have hx : |metricSymbol P k| ≤ 4*D*frequency k := by
    refine (symbol_cost P k).trans ?_
    have hb : ‖P‖ ≤ D := h.matrix
    linarith only [mul_le_mul_of_nonneg_right hb hf]
  have hw := h.scalar
  rw [at_origin] at hw he
  rw [smooth_shade] at he
  have hy : |(1-shade s k)*f 0| ≤ D*frequency k := by
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr (shade_le hs k))]
    refine (mul_le_mul_of_nonneg_right (shade_loss hs k) (abs_nonneg _)).trans ?_
    linarith only [mul_le_mul_of_nonneg_right hw hf,mul_nonneg h.positive hf]
  rw [← abs_of_pos (shade_pos s k),← abs_mul]
  exact abs_le.mpr (by constructor <;> linarith only [(abs_le.mp he).1,(abs_le.mp he).2,
    (abs_le.mp hx).1,(abs_le.mp hx).2,(abs_le.mp hy).1,(abs_le.mp hy).2])

end Critical.Tangent.Cubic.Feed.Scalar
