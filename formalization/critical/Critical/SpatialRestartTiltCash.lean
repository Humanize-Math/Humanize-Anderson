import Critical.SpatialRestartTiltShade
import Critical.SpatialRestartTiltRates
import Critical.TransitArcScalarTierNumerics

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
variable {b c m n : ℕ}

theorem log_lower (hn : Wide N) : 1 ≤ Real.log (H) := by
  have he := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (2:ℝ)⁻¹)
  rw [Real.log_inv] at he
  have hf := Real.log_le_log (by norm_num : (0:ℝ) < 2 * 2)
    (show (2:ℝ) * 2 ≤ H by linarith only [hn.2.1])
  rw [Real.log_mul (by norm_num) (by norm_num)] at hf
  linarith only [hf,he]

theorem paid (hn : Wide N) (hm : m ≤ b) :
    1/(H)^b ≤ cash N r t m n :=
  (cheaper hn hm).trans (le_add_of_nonneg_right (by
    have hh : 0 < H := by linarith only [hn.2.1]
    positivity))

theorem fresh (hn : Wide N) (hf : u-18*Real.log (H) ≤ t) (hm : m ≤ b) (hl : n+18 ≤ c) :
    cash N r t b c ≤ cash N r u m n := by
  have hh : 0 < H := by linarith only [hn.2.1]
  have hw : Real.exp (r-t) ≤ (H)^18 * Real.exp (r-u) :=
    recent (n:=18) hn (by norm_num;linarith only [hf])
  exact add_le_add (cheaper hn hm)
    ((mul_le_mul (cheaper hn hl) hw (Real.exp_pos _).le (by positivity)).trans_eq (by
      rw [pow_add];field_simp;ring))

theorem older (hn : Wide N) (hr : t ≤ u-18*Real.log (H)) (hc : 0 ≤ d)
    (hl : m ≤ b+36) {z : ℂ}
    (h : shade (radiusTime t) k * ‖z‖ ≤ d*(1/(H)^b)*(radiusTime t*frequency k)) :
    shade (radiusTime u) k * ‖z‖ ≤ (32*d)*cash N r u m n := by
  have hh : 0 < H := by linarith only [hn.2.1]
  have hx : Real.exp (2*(t-u)) ≤ 1/(H)^36 :=
    remote (n:=18) hn (by norm_num;exact hr)
  have he : t ≤ u-1 := by linarith only [log_lower hn,hr]
  refine (dampen he (by positivity) h).trans ((mul_le_mul_of_nonneg_left hx
    (by positivity)).trans ?_)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (paid hn hl) (by positivity))
  rw [pow_add]
  field_simp

theorem switched (hn : Wide N) (hr : r ≤ t) :
    (H)*cash N r t 197 149 ≤ 2*(1/(H)^148) := by
  have hh : 0 < H := by linarith only [hn.2.1]
  have hp := cheaper hn (show 149 ≤ 197 by decide)
  have he := mul_le_of_le_one_right (show 0 ≤ 1/(H)^149 by positivity)
    (Real.exp_le_one_iff.mpr (sub_nonpos.mpr hr))
  exact (mul_le_mul_of_nonneg_left (add_le_add hp he) hh.le).trans_eq (by field_simp;ring)

end Tilt
end Critical.Tangent.Cubic.Feed.Scalar

