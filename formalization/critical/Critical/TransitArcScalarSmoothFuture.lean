import Critical.TransitArcScalarSmoothDelta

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


open Warm (leg shade shade_pos shade_le smooth)
open LinearFlow.Meter (symbol_cost)
variable {u D : ℝ}

theorem square_polynomial (hs : 0 ≤ s) (hu : s ≤ 1) (k : I) :
    shade s k * (s*(1+frequency k))^2 ≤ 2048 := by
  obtain ⟨hl,hr⟩ := shade_poly hs k
  have hh := (shade_pos s k).le
  have ht := shade_le hs k
  have hf : 0 ≤ frequency k := squareSum_nonneg _
  have hx : s*(1+frequency k) ≤ 1+s*frequency k := by linarith only [hu]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hx 2) hh).trans ?_
  linarith only [hl,hr,ht]

theorem smooth_future {f : I → ℝ}
    (hs : 0 ≤ s) (hu : s ≤ u) (hv : u ≤ 1)
    (h : Cubic.Variation (smooth s f) s s D) (k : I) :
    shade u k^2*(u * |f k - f 0|) ≤ 4096*D := by
  have hp := hs.trans hu
  have hh := (shade_pos u k).le
  have hd := h.positive
  have he := (mul_le_mul_of_nonneg_right (shade_anti hu k) (abs_nonneg _)).trans (smooth_delta hs h k)
  have hc := (mul_le_mul_of_nonneg_right hu (show 0 ≤ D*(1+frequency k)^2 by positivity))
  have hl := mul_le_mul_of_nonneg_left (square_polynomial hp hv k) hd
  have hr := mul_le_mul_of_nonneg_left (shade_poly hp k).1 hd
  linarith only [mul_le_mul_of_nonneg_left he (mul_nonneg hh hp),
    mul_le_mul_of_nonneg_left hc (mul_nonneg hh hp),hl,hr,hd]

theorem marked_future {P : Coordinates.Kinetic}
    (hu : 0 ≤ u) (h : ‖P‖ ≤ D) (k : I) :
    shade u k^2*(u * |metricSymbol P k|) ≤ 64*D := by
  have hf : 0 ≤ frequency k := squareSum_nonneg _
  have hd := (norm_nonneg _).trans h
  have hz : |metricSymbol P k| ≤ 4*D*frequency k := by
    refine (symbol_cost P k).trans ?_
    linarith only [mul_le_mul_of_nonneg_right h hf]
  have hh := (shade_pos u k).le
  have ht : shade u k^2 ≤ shade u k := by
    rw [sq];exact mul_le_of_le_one_left hh (shade_le hu k)
  refine (mul_le_mul ht (mul_le_mul_of_nonneg_left hz hu)
    (mul_nonneg hu (abs_nonneg _)) hh).trans ?_
  linarith only [mul_le_mul_of_nonneg_left (shade_poly hu k).1 hd]

end Critical.Tangent.Cubic.Feed.Scalar
