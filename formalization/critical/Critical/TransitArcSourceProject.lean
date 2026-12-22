import Critical.TransitArcSourceHeat
import Critical.TransitArcMeanProject
import Critical.OriginMassReal

noncomputable section
namespace Critical.Tangent.Cubic.Feed
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol} {V : Channels Ω}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

open LinearFlow.Meter TwoLoop.Return.Difference.Fourth

def Low (k : I) := squareSum (periodicFrequency 1 k) ≤ 128

theorem Low.neg {k : I} (h : Low k) : Low (-k) := by
  simpa [Low,squareSum,periodicFrequency,gridPoint] using h

/-- Measuring the kinetic row after subtracting the scalar zero mode.
The subtraction sign comes from the Fourier matrix extraction. -/
theorem project_change {J : Coordinates.Kinetic} {E : ℝ}
    (h : ∀ k, Low k → ‖change μ a t V (metricSymbol J k) k +
      change μ a t V (metricSymbol J k) (-k)‖ ≤ E) :
    ‖Match.project (force μ a t V) - (speedAt μ a t V).re • J‖ ≤ E := by
  let c := (speedAt μ a t V).re
  have he : Match.project (force μ a t V + c • metricSymbol J) =
      Match.project (force μ a t V) - c • J := by
    rw [map_add,map_smul,project_metric,smul_neg,sub_eq_add_neg]
  rw [← he]
  apply Shield.Method.Vary.Gauge.project_small
  intro k hk
  have hm := (Complex.abs_re_le_norm _).trans (h k hk)
  rw [← abs_neg]
  convert hm using 2
  simp only [force,Pi.add_apply,Pi.smul_apply,smul_eq_mul,even_zero,even_neg,even_apply,
    symbol_zero,symbol_even,change,raw,Complex.add_re,Complex.sub_re,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,c]
  ring

end Critical.Tangent.Cubic.Feed
