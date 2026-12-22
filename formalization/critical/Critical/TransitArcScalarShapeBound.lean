import Critical.TransitArcScalarShapes
import Critical.FastMetricJet

noncomputable section
namespace Critical.LinearFlow.Meter.Trace
open Set MeasureTheory Filter Topology PAM4D FixedMass Shield.Alarm.Mass
open scoped FixedMass
local instance arcScalarShapeBound : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => Grid 4
variable {s : ℝ} {L : Coordinates.Kinetic}

theorem insertion_le (hs : 0 < s) (hL : ‖L‖ ≤ 1) (k : I) :
    |metricSymbol L k*cutoffGreenSymbol s (massiveFrequency 1 k)| ≤ 4 := by
  let p := massiveFrequency 1 k
  have hp : 0 < p := massiveFrequency_pos zero_lt_one k
  have hk := cutoffGreenSymbol_pos hs hp
  have hf : 0 ≤ frequency k := squareSum_nonneg _
  have hx : |metricSymbol L k| ≤ 4*p := by
    refine (symbol_cost L k).trans ?_
    change _ ≤ 4*(1+frequency k)
    linarith only [mul_le_mul_of_nonneg_right hL hf]
  rw [abs_mul,abs_of_pos hk]
  refine (mul_le_mul_of_nonneg_right hx hk.le).trans ?_
  rw [mul_assoc,mul_comm p,cutoffGreenSymbol_mul_mass hp]
  have hh : 0 ≤ freeHeatSymbol s p := (Real.exp_pos _).le
  linarith only [hh]

theorem kernel_bound (hs : 0 < s) (k : I) : |kernelSum s k| ≤ 6*s := by
  have hp := massiveFrequency_pos zero_lt_one k
  have h₀ := cutoffGreenSymbol_pos hs zero_lt_one
  have h₁ := cutoffGreenSymbol_pos hs hp
  rw [kernelSum,abs_of_nonneg (by positivity)]
  linarith only [cutoffGreenSymbol_le_time (τ:=s) hp,cutoffGreenSymbol_le_time (τ:=s) zero_lt_one]

theorem insertion_bound (hs : 0 < s) (hL : ‖L‖ ≤ 1) (k : I) :
    |insertedSum s L k| ≤ 64*s := by
  let K := cutoffGreenSymbol s (massiveFrequency 1 k)
  have he : insertedSum s L k = -(metricSymbol L k*K*(4*s+12*K)) := by
    unfold K insertedSum
    ring
  have hp := massiveFrequency_pos zero_lt_one k
  have hk : 0 < K := cutoffGreenSymbol_pos hs hp
  have hu : K ≤ s := cutoffGreenSymbol_le_time hp
  rw [he,abs_neg,abs_mul,abs_of_pos (by positivity : 0 < 4*s+12*K)]
  exact (mul_le_mul_of_nonneg_right (insertion_le hs hL k)
    (by positivity : 0 ≤ 4*s+12*K)).trans (by linarith only [hu])

end Critical.LinearFlow.Meter.Trace
