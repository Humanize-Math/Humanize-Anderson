import Critical.SpatialRestartTiltRates
import Critical.SpatialRestartTiltSmooth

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
open Warm (wheel_discount)
variable {m w : I}

theorem scalar_sum (hn : Wide N) {g : I → ℂ} {z : ℂ}
    (h : HasSum (fun w => coeff a t w * g w) z) (hd : 0 ≤ d)
    (hw : ∀ w, shade (radiusTime t) w * (shade (radiusTime t) k * ‖g w‖) ≤
      2*(d*radiusTime t)) :
    shade (radiusTime t) k * ‖z‖ ≤ (H)*d := by
  let s := radiusTime t
  have hs : 0 < s := pos t
  have hx : HasSum (fun w => coeff a t w * ((shade s k:ℂ)*g w)) ((shade s k:ℂ)*z) :=
    (h.mul_left (shade s k:ℂ)).congr_fun fun w => mul_left_comm _ _ _
  have hb : ‖(shade s k:ℂ)*z‖ ≤ 128*Stay.traceMass*(2*d) := by
    refine trace_bound (by positivity) hx ?_
    intro w
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (shade_pos _ _).le]
    have he : damping s w ≤ shade s w := by simpa only [shade,pow_two] using wheel_discount hs.le w
    have hh : s ≤ weight s w := (Warm.shade_weight hs.le w).trans
      (mul_le_of_le_one_left (weight_pos hs _).le (Warm.shade_le hs.le w))
    exact (mul_le_mul_of_nonneg_right he
      (mul_nonneg (shade_pos _ _).le (norm_nonneg _))).trans ((hw w).trans
        ((mul_assoc (2:ℝ) d s).ge.trans (mul_le_mul_of_nonneg_left hh (by positivity))))
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (shade_pos _ _).le] at hb
  exact hb.trans (le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right hn.2.2 hd))

theorem column_sum (hn : Wide N) {g : I → Column} {z : Column}
    (h : HasSum (fun w => coeff a t w • g w) z) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hw : ∀ w, let s := radiusTime t
               shade s w * (shade s k * ‖(g w).1‖) ≤ 2*(d*s) ∧
               shade s w * (shade s k * ‖(g w).2‖) ≤ 2*(e*s)) :
    shade (radiusTime t) k * ‖z.1‖ ≤ (H)*d ∧
    shade (radiusTime t) k * ‖z.2‖ ≤ (H)*e := by
  exact ⟨scalar_sum (g:=fun w => (g w).1) (a:=a) hn
      (h.map (ContinuousLinearMap.fst ℂ ℂ ℂ) continuous_fst) hd (fun w => (hw w).1),
    scalar_sum (g:=fun w => (g w).2) (a:=a) hn
      (h.map (ContinuousLinearMap.snd ℂ ℂ ℂ) continuous_snd) he (fun w => (hw w).2)⟩

theorem merge {z y : ℂ} {s : ℝ} (hd : shade s w*(shade s k*‖z‖) ≤ d)
    (he : shade s w*(shade s k*‖y‖) ≤ d) :
    shade s w*(shade s k*‖z+y‖) ≤ 2*d := by
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (norm_add_le z y) (shade_pos _ _).le) (shade_pos _ _).le).trans ?_
  rw [mul_add,mul_add,two_mul]
  exact add_le_add hd he

end Tilt
end Critical.Tangent.Cubic.Feed.Scalar

