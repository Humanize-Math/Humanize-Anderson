import Critical.TransitArcScalarPrincipal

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



theorem main_zero (s : ℝ) : main s 0 = 2*s*Real.exp (-s) := by
  rw [main,show massiveFrequency 1 (0:I) = 1 by
    change 1 + frequency (0:I) = 1
    simp [frequency,squareSum,periodicFrequency,gridPoint],freeHeatSymbol,mul_one]

theorem main_difference (hs : 0 < s) : |2*s-main s 0| ≤ 2*s^2 := by
  rw [main_zero]
  have he := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs.le)
  rw [abs_of_nonneg (sub_nonneg.mpr (mul_le_of_le_one_right (by positivity) he))]
  linarith only [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-s)) hs.le]

theorem green_difference (hs : 0 < s) : |s-cutoffGreenSymbol s 1| ≤ s^2 := by
  rw [abs_of_nonneg (sub_nonneg.mpr (cutoffGreenSymbol_le_time zero_lt_one))]
  have hh := mul_le_mul_of_nonneg_right (Real.add_one_le_exp s) (Real.exp_pos (-s)).le
  rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at hh
  rw [cutoffGreenSymbol,freeHeatSymbol,div_one,mul_one]
  linarith only [hh,mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-s)) hs.le]

theorem metric_main (hs : 0 < s) (hl : ‖L‖ ≤ 1) (k : I) :
    |metricSymbol L k*main s k| ≤ 8 := by
  let p := massiveFrequency 1 k
  have hp : 0 < p := massiveFrequency_pos zero_lt_one k
  have hf : 0 ≤ frequency k := squareSum_nonneg _
  have hx : |metricSymbol L k| ≤ 4*p := by
    refine (LinearFlow.Meter.symbol_cost L k).trans ?_
    change _ ≤ 4*(1+frequency k)
    linarith only [mul_le_mul_of_nonneg_right hl hf]
  have hu : 0 < main s k := mul_pos (by positivity) (Real.exp_pos _)
  rw [abs_mul,abs_of_pos hu]
  refine (mul_le_mul_of_nonneg_right hx hu.le).trans ?_
  have he : s*p ≤ Real.exp (s*p) := by linarith only [Real.add_one_le_exp (s*p)]
  change 4*p*(2*s*Real.exp (-s*p)) ≤ 8
  rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,← mul_div_assoc,div_le_iff₀ (Real.exp_pos _)]
  linarith only [he]

theorem mismatch_bound (hs : 0 < s) (hl : ‖L‖ ≤ 1) (k : I) :
    |mismatch s L k| ≤ 64*s^2 := by
  unfold mismatch
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_mul (4*_),abs_mul (4:ℝ),abs_of_pos (by norm_num : (0:ℝ) < 4)]
  have h₁ : |tiltAt s L k| ≤ 4 := insertion_le hs hl k
  exact (add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 4))
    (main_difference hs) (abs_nonneg _) (by norm_num))
    (mul_le_mul (mul_le_mul_of_nonneg_left (metric_main hs hl k) (by norm_num : (0:ℝ) ≤ 4))
      (green_difference hs) (abs_nonneg _) (by norm_num))).trans_eq (by ring)

end Critical.Tangent.Cubic.Feed.Scalar
