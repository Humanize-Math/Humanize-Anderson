import Critical.TransitArcScalarRecentTurn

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


open Warm (shade shade_pos shade_le)
variable {u : ℝ} {F : I → ℝ} {k : I} {P : Coordinates.Kinetic}

theorem first_estimate (hn : Wide N) (hs : 0 ≤ σ) (ht : 0 ≤ s)
    (hu : t ≤ u) (hx : 1/(H)^2 ≤ Real.exp (r-t))
    (hf : shade s k*(s*|F k|) ≤ (H)^11*σ) (hp : ‖P‖ ≤ σ) :
    pay s k * |F k + metricSymbol P k| ≤
      σ*((1+(u-t))/(H)^28+(H)^14*Real.exp (r-t)) := by
  have hh : 1 ≤ H := by linarith only [hn.2.1]
  have hv := zero_lt_one.trans_le hh
  have h₀ : shade s k^2 ≤ shade s k := by
    rw [sq]
    exact mul_le_of_le_one_left (shade_pos _ _).le (shade_le ht k)
  have he := (mul_le_mul_of_nonneg_right h₀ (mul_nonneg ht (abs_nonneg _))).trans hf
  have h₁ := marked_future ht hp k
  rw [pay]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (mul_nonneg (sq_nonneg _) ht)).trans ?_
  rw [mul_add,mul_assoc,mul_assoc]
  refine (add_le_add he h₁).trans ?_
  have h₂ : (H)^11 + 64 ≤ (H)^14 * Real.exp (r-t) := by
    have hc : (H)^11 + 64 ≤ (H)^12 := by
      have ha := mul_le_mul_of_nonneg_right (show 65 ≤ H by linarith only [hn.2.1])
        (show 0 ≤ (H)^11 by positivity)
      linarith only [ha,one_le_pow₀ hh (n:=11)]
    exact hc.trans (le_trans (le_of_eq (by field_simp;ring))
      (mul_le_mul_of_nonneg_left hx (by positivity)))
  have h₃ : 0 ≤ (1+(u-t))/(H)^28 :=
    div_nonneg (add_nonneg zero_le_one (sub_nonneg.mpr hu)) (by positivity)
  linarith only [mul_le_mul_of_nonneg_left h₂ hs,mul_nonneg hs h₃]

end Critical.Tangent.Cubic.Feed.Scalar
