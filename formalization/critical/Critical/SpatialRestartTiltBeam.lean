import Critical.SpatialRestartTiltPorts
import Critical.TransitArcScalarHeatSquare
import Critical.TransitArcScalarMismatch

noncomputable section
namespace Critical.Tangent.Cubic.Feed.Scalar
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 550000
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol} {V : Channels Ω} {Y : ℕ → ℝ → Channels Ω}
variable {K N σ d e r s u : ℝ} {x L : Coordinates.Kinetic}
open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)
open LinearFlow.Meter (metricSymbol)
open Warm (leg shade shade_pos)
local notation "I" => Grid 4
local notation "H" => Origin.root N
variable {k i j l : I}

namespace Tilt
open Warm (unit_frequency)

/-- The marked source after isolating the derivative of the tilt. -/
def blade (s σ : ℝ) (L : Coordinates.Kinetic) (k : I) :=
  2 * (main s k:ℂ) * σ * metricSymbol L k

def edge (μ : Measure Ω) (V : Channels Ω) (a : RealAxis.HeatSymbol) (t σ : ℝ)
    (L : Coordinates.Kinetic) (k : I) :=
  bee μ V a t k + blade (radiusTime t) σ L k

theorem blade_size (hs : 0 ≤ σ) (hu : 0 < s) (hl : ‖L‖ ≤ 1) (k : I) :
    ‖blade s σ L k‖ ≤ 16*σ := by
  simp only [blade,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs,
    Complex.norm_ofNat]
  have he := metric_main hu hl k
  rw [abs_mul] at he
  linarith only [mul_le_mul_of_nonneg_right he hs]

theorem symbol_nil (L : Coordinates.Kinetic) : metricSymbol L 0 = 0 := by
  have he := LinearFlow.Meter.symbol_cost L 0
  simpa [frequency,squareSum,periodicFrequency,gridPoint] using he

theorem blade_nil (s σ : ℝ) (L : Coordinates.Kinetic) : blade s σ L 0 = 0 := by
  simp [blade,symbol_nil]

theorem coeff_change (a : RealAxis.HeatSymbol) (t : ℝ) (k : I) :
    let s := radiusTime t
    ‖coeff a t k - coeff a t 0‖ ≤ 12*s*(s*frequency k) := by
  intro s
  have hs : 0 < s := pos _
  have hx : frequency 0 = 0 := by simp [frequency,periodicFrequency,gridPoint]
  by_cases hk : k = 0
  · rw [hk,hx,sub_self,norm_zero,mul_zero,mul_zero]
  have hf := unit_frequency hk
  have hu (j : I) (hj : frequency j ≤ frequency k) : ‖coeff a t j - (2*s:ℝ)‖ ≤
      6*s*(s*frequency k) := by
    have hh : a.ω j ≤ 3*frequency k := by linarith only [a.upper j,hj,hf]
    rw [coeff,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,multiplier]
    change |2*s*Real.exp (-s*a.ω j) - 2*s| ≤ _
    rw [neg_mul]
    rw [abs_of_nonpos (sub_nonpos.mpr (mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hs.le (a.pos j).le)))))]
    linarith only [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(s*a.ω j))) hs.le,
      mul_le_mul_of_nonneg_left hh (sq_nonneg s)]
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((2*s:ℝ):ℂ) _).trans ?_
  rw [norm_sub_rev _ (coeff a t 0)]
  linarith only [hu k le_rfl,hu 0 (hx.le.trans (zero_le_one.trans hf))]

end Tilt
end Critical.Tangent.Cubic.Feed.Scalar

