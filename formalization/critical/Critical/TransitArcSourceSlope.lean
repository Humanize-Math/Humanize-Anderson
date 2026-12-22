import Critical.TransitArcSourceZero
import Critical.AlarmTransportDerivatives

noncomputable section
namespace Critical.Tangent.Cubic.Feed
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol} {V : Channels Ω}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

open Shield.Alarm.Mass (link link_deriv)

/-- Differentiating a zero-mode counterterm allows the mean product
to cancel inside the derivative without estimating the time derivative
of the rescaled ordinary mean separately. -/
def factor (a : RealAxis.HeatSymbol) (t : ℝ) : ℂ := 2 * (link a t 0 : ℂ)

theorem factor_norm (a : RealAxis.HeatSymbol) (t : ℝ) :
    ‖factor a t‖ ≤ 2*radiusTime t := by
  have he : 0 < link a t 0 := cutoffGreenSymbol_pos (pos _) (a.pos _)
  rw [factor,norm_mul,Complex.norm_ofNat,Complex.norm_real,Real.norm_of_nonneg he.le]
  exact mul_le_mul_of_nonneg_left (cutoffGreenSymbol_le_time (a.pos 0)) zero_le_two

def mark (μ : Measure Ω) (a : RealAxis.HeatSymbol) (t : ℝ) (V : Channels Ω) :=
  factor a t * Z μ V 0

def speedAt (μ : Measure Ω) (a : RealAxis.HeatSymbol) (t : ℝ) (V : Channels Ω) :=
  2*P μ a t V 0 + factor a t * center μ a t V + mark μ a t V * P μ a t V 0

theorem ZeroFlow.derivative {W : ℝ → Channels Ω} (h : ZeroFlow μ a t W) :
    HasDerivAt (fun s => mark μ a s (W s)) (speedAt μ a t (W t)) t := by
  have hd : HasDerivAt (factor a) (2 * coeff a t 0) t :=
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (link_deriv a t 0)).const_mul 2
  convert hd.mul h.deriv using 1
  unfold speedAt mark P
  ring

theorem mark_bound {Q : ℝ} (h : 2*radiusTime t*‖Z μ V 0‖ ≤ Q) :
    ‖mark μ a t V‖ ≤ Q := by
  rw [mark,norm_mul]
  exact (mul_le_mul_of_nonneg_right (factor_norm _ _) (norm_nonneg _)).trans h

end Critical.Tangent.Cubic.Feed
