import Critical.TransitArcScalarTailSlope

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


variable {T A C U z : ℝ}

theorem terminal_window (hn : Wide N) (ht : T-(3/5)*Real.log N ≤ t) :
    1/(H)^30 ≤ Real.exp ((t-T)/2) := by
  have hp := zero_lt_one.trans_le hn.1
  unfold Origin.root
  rw [← Real.rpow_mul_natCast hp.le,Real.rpow_def_of_pos hp,one_div,
    ← Real.exp_neg,Real.exp_le_exp]
  push_cast
  linarith only [ht]

theorem late_rotation (hn : Wide N) (hs : 0 < σ)
    (ht : T-(3/5)*Real.log N ≤ t) (hz : Real.exp (z-t) ≤ 1/N)
    (hc : ThirdCap μ V N σ z t) (a : RealAxis.HeatSymbol) (r v : ℝ) :
    ‖rotation a t (variation μ V) 0 0‖ ≤ σ*(2/N*tailWeight N r T t v) := by
  have hp := zero_lt_one.trans_le hn.1
  have h₀ := (cheaper hn (by decide : 30 ≤ 35)).trans
    ((terminal_window hn ht).trans (tail_transient hp r T t v))
  refine (rotation_price (F:=variation μ V) (mul_nonneg hs.le (corner_pos hn z t 36).le)
    (fun k => (hc k).2.2) a).trans ?_
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ hs.le
  refine (corner_absorb hn (by decide : 35+1 ≤ 36) hn.2.2).trans ?_
  rw [cornerCost,mul_comm (2/N)]
  exact mul_le_mul h₀ (by rw [show (2:ℝ)=1+1 from one_add_one_eq_two.symm,add_div]; exact add_le_add le_rfl hz : 1/N+Real.exp (z-t) ≤ 2/N)
    (by positivity) (tail_positive hp r T t v).le

theorem late_mass (hn : Wide N) (hs : 0 < σ) (hu : 0 ≤ U) (hy : t ≤ T)
    (ht : T-(3/5)*Real.log N ≤ t)
    (h : radiusTime t*‖Feed.B μ V 0‖ ≤ tangentSize (H) σ + 4*(Real.exp (t-T)*(U*σ)))
    (r v : ℝ) :
    radiusTime t*‖Feed.B μ V 0‖ ≤ σ*((1+4*U)*tailWeight N r T t v) := by
  have hp := zero_lt_one.trans_le hn.1
  have he := tail_transient hp r T t v
  have h₀ := (terminal_window hn ht).trans he
  have h₁ := (Real.exp_le_exp.mpr (by linarith only [hy] : t-T ≤ (t-T)/2)).trans he
  refine h.trans ?_
  rw [tangentSize,div_eq_mul_one_div]
  linarith only [mul_le_mul_of_nonneg_left h₀ hs.le,
    mul_le_mul_of_nonneg_left h₁ (mul_nonneg hu hs.le)]

end Critical.Tangent.Cubic.Feed.Scalar
