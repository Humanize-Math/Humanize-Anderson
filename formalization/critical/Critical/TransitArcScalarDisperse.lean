import Critical.TransitArcScalarSmoothFuture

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
open LinearFlow.Meter (symbol_cost)
open TwoLoop.Return.Difference.Fourth (remainder)
variable {u : ℝ} {F : I → ℝ} {k : I}

theorem disperse_initial (hn : Wide N) (hs : 0 ≤ s) (hσ : 0 ≤ σ)
    (h : ∀ i, shade s i*(s*|F i|) ≤ (H)^11*σ)
    (hp : ‖Match.project F‖ ≤ (H)^14*σ)
    (hd : s*frequency k ≤ 1 → s*|remainder F k| ≤ (H)^15*σ*(s*frequency k)^2) :
    shade s k*(s*|remainder F k|) ≤ (H)^15*σ*(s*frequency k)^2 := by
  rcases le_total (s*frequency k) 1 with hl|hl
  · exact (mul_le_of_le_one_left (mul_nonneg hs (abs_nonneg _)) (shade_le hs k)).trans (hd hl)
  let J := metricSymbol (Match.project F) k
  have hh : 1 ≤ H := by linarith only [hn.2.1]
  have hv := zero_lt_one.trans_le hh
  have hf : 0 ≤ frequency k := squareSum_nonneg _
  have hx : |J| ≤ 4*((H)^14*σ)*frequency k := by
    refine (symbol_cost _ k).trans ?_
    linarith only [mul_le_mul_of_nonneg_right hp hf]
  have h₀ := h 0
  rw [shade_formula] at h₀
  simp [frequency,squareSum,periodicFrequency,gridPoint] at h₀
  have ha := (shade_pos s k).le
  have h₁ := mul_le_of_le_one_left (mul_nonneg hs (abs_nonneg (F 0))) (shade_le hs k)
  have h₂ := mul_le_of_le_one_left (mul_nonneg hs (abs_nonneg J)) (shade_le hs k)
  have he : |remainder F k| ≤ |F k|+|F 0|+|J| := by
    change |F k-F 0- -J| ≤ _
    rw [sub_neg_eq_add]
    exact (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
  have h₃ : (H)^11*σ ≤ (H)^14*σ*(s*frequency k) :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hh (by decide)) hσ).trans
      (le_mul_of_one_le_right (by positivity) hl)
  have h₄ : 6*((H)^14*σ)*(s*frequency k) ≤ (H)^15*σ*(s*frequency k)^2 := by
    rw [show (H)^15 = (H)*(H)^14 from pow_succ' _ 14]
    have hc : 6 ≤ (H)*(s*frequency k) :=
      (show 6 ≤ H by linarith only [hn.2.1]).trans (le_mul_of_one_le_right hv.le hl)
    linarith only [mul_le_mul_of_nonneg_right hc (show 0 ≤ (H)^14*σ*(s*frequency k) by positivity)]
  linarith only [h k,h₀,h₁,h₂,h₃,h₄,mul_le_mul_of_nonneg_left hx hs,
    mul_le_mul_of_nonneg_left he (mul_nonneg ha hs)]

theorem disperse_scaled (hs : 0 < s) (hu : s ≤ u) {D : ℝ} (hd : 0 ≤ D)
    (h : shade s k*(s*|F k|) ≤ D*(s*frequency k)^2) :
    shade u k^2*(u * |F k|) ≤ 1024*D*(s/u) := by
  have hp := hs.trans_le hu
  have he := (mul_le_mul_of_nonneg_right (shade_anti hu k)
    (mul_nonneg hs.le (abs_nonneg _))).trans h
  have hf := (shade_pos u k).le
  rw [← mul_div_assoc,le_div_iff₀ hp]
  apply le_of_mul_le_mul_left _ hs
  linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ shade u k*u^2 by positivity),
    mul_le_mul_of_nonneg_left (shade_poly hp.le k).2 (show 0 ≤ D*s^2 by positivity)]

end Critical.Tangent.Cubic.Feed.Scalar
