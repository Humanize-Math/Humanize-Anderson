import Critical.TransitArcScalarMeanRecent
import Critical.FastWaveRead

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
open TwoLoop.Return.Difference.Fourth (remainder)
variable {u : ℝ} {F : I → ℝ} {k : I} {P : Coordinates.Kinetic}

open LinearFlow.Meter (symbol_sub refSymbol symbol_add)

theorem symbol_difference (X Y : Coordinates.Kinetic) (k : I) :
    metricSymbol (X-Y) k = metricSymbol X k - metricSymbol Y k := by
    have hu (Z : Coordinates.Kinetic) : refSymbol Z k - refSymbol 0 k = metricSymbol Z k := by
      simpa only [sub_zero] using symbol_sub 0 Z k
    rw [← symbol_sub,← hu X,← hu Y,sub_sub_sub_cancel_right]

theorem symbol_scale (X : Coordinates.Kinetic) (σ : ℝ) (k : I) :
    metricSymbol (σ • X) k = σ * metricSymbol X k := by
    rw [← sub_zero (σ • X),← symbol_sub]
    have he := symbol_add 0 X σ k
    rw [zero_add] at he
    rw [he,add_sub_cancel_left]

theorem middle_estimate (hn : Wide N) (hs : 0 ≤ σ) (ht : 0 ≤ s)
    (hu : t ≤ u)
    (hf : pay s k * |remainder F k| ≤ σ*(1/(H)^28/4+(H)^14*Real.exp (r-t)))
    (hm : s*|F 0| ≤ σ/(H)^29)
    (hp : ‖P-Match.project F‖ ≤ σ/(H)^35*(u-t)+σ/N) :
    pay s k * |F k + metricSymbol P k| ≤
      σ*((1+(u-t))/(H)^28+(H)^14*Real.exp (r-t)) := by
  have hh : 0 < H := by linarith only [hn.2.1]
  have hw : pay s k ≤ s := mul_le_of_le_one_left ht
    (pow_le_one₀ (shade_pos _ _).le (shade_le ht k))
  have hl := (mul_le_mul_of_nonneg_right hw (abs_nonneg _)).trans hm
  have he : σ/(H)^29 ≤ σ*(1/(H)^28/4) :=
    le_trans (le_of_eq (by ring))
      ((mul_le_mul_of_nonneg_right (show 1 ≤ (H)/4 by linarith only [hn.2.1])
        (show 0 ≤ σ/(H)^29 by positivity)).trans_eq (by field_simp;ring))
  have ha := (marked_future ht hp k).trans (angle_balance hn hs hu)
  have hz : F k + metricSymbol P k =
      remainder F k + F 0 + metricSymbol (P-Match.project F) k := by
    change _ = (F k-F 0- -metricSymbol (Match.project F) k) + _ + _
    rw [symbol_difference]
    ring
  rw [hz]
  have hy := (abs_add_le (remainder F k+F 0) (metricSymbol (P-Match.project F) k)).trans
    (add_le_add (abs_add_le _ _) le_rfl)
  refine (mul_le_mul_of_nonneg_left hy (show 0 ≤ pay s k from
    mul_nonneg (sq_nonneg _) ht)).trans ?_
  have h₀ : 0 ≤ σ*((u-t)/(H)^28) :=
    mul_nonneg hs (div_nonneg (sub_nonneg.mpr hu) (by positivity))
  rw [← mul_assoc] at ha
  change pay s k * _ ≤ _ at ha
  rw [add_div] at ha ⊢
  linarith only [ha,hf,hl,he,h₀,show 0 ≤ σ*(1/(H)^28) by positivity]

end Critical.Tangent.Cubic.Feed.Scalar
