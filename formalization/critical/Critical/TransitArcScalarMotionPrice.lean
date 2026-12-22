import Critical.TransitArcScalarMotionTemplate
import Critical.TransitArcScalarReadings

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


variable {Q : ℝ → Coordinates.Kinetic} {D : Coordinates.Kinetic}

theorem insertion_price (hn : Wide N) (hs : 0 < s) (hb : |b| ≤ 1/(H)^99)
    (D : Coordinates.Kinetic) (k : I) :
    |b^2 * insertedSum s D k| ≤ 1/(H)^197*‖D‖*weight s k := by
  have hh : 0 < H := by linarith only [hn.2.1]
  have hw : s ≤ weight s k := warm_small hs.le k
  have hb' : |b^2| ≤ 1/(H)^198 := by
    rw [sq,abs_mul]
    exact (mul_le_mul hb hb (abs_nonneg _) (by positivity)).trans_eq
      (by rw [one_div_mul_one_div,← pow_add])
  have he : 64*(1/(H)^198) ≤ 1/(H)^197 := by
    refine (mul_le_mul_of_nonneg_right (by linarith only [hn.2.1] : 64 ≤ H)
      (by positivity : 0 ≤ 1/(H)^198)).trans_eq ?_
    field_simp
    ring
  rw [abs_mul]
  refine (mul_le_mul hb' (insertion_motion hs D k) (abs_nonneg _) (by positivity)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul
    (mul_le_mul_of_nonneg_right he (norm_nonneg D)) hw hs.le (by positivity))
  ring

theorem motion_price (hn : Wide N) (hs : 0 < s) (hb : |b| ≤ 1/(H)^99)
    (hd : ‖D‖ ≤ 1/(H)^35) (k : I) (r t : ℝ) :
    |b^2 * insertedSum s D k| ≤ cornerCost N r t 132*weight s k := by
  have hp := zero_lt_one.trans_le hn.1
  have hh : 0 < H := by linarith only [hn.2.1]
  refine (insertion_price hn hs hb D k).trans (mul_le_mul_of_nonneg_right ?_
    (weight_pos hs k).le)
  refine (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 1/(H)^197)).trans ?_
  unfold cornerCost
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (Real.exp_pos (r-t)).le) (by positivity))
  rw [one_div_mul_one_div,one_div_mul_one_div,show (H)^132*N = (H)^132*(H)^100 from
    congrArg (fun q => (H)^132*q) (hundred hp).symm,← pow_add,← pow_add]

theorem motion_budget (hn : Wide N) (r t : ℝ) :
    cornerCost N r t 133 + cornerCost N r t 112 + cornerCost N r t 132 ≤
      cornerCost N r t 111 := by
  have hp := zero_lt_one.trans_le hn.1
  have hh : 0 < H := by linarith only [hn.2.1]
  have he := corner_absorb (r:=r) (t:=t) hn (by decide : 111+1 ≤ 112)
    (by linarith only [hn.2.1] : 3 ≤ H)
  have hc (n : ℕ) (h : 112 ≤ n) : cornerCost N r t n ≤ cornerCost N r t 112 :=
    mul_le_mul_of_nonneg_right (cheaper hn h) (by positivity)
  linarith only [he,hc 132 (by decide),hc 133 (by decide)]

end Critical.Tangent.Cubic.Feed.Scalar
