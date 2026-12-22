import Critical.TransitArcScalarCenter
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


variable {i j l : ℕ}

theorem corner_constant (hn : Wide N) (hi : i+100 ≤ j+l) (r t : ℝ) :
    1/(H)^j * (1/(H)^l) ≤ cornerCost N r t i := by
  have hp := zero_lt_one.trans_le hn.1
  have hh : 0 < H := by linarith only [hn.2.1]
  rw [one_div_mul_one_div,← pow_add]
  refine (cheaper hn hi).trans ?_
  rw [pow_add,hundred hp,← one_div_mul_one_div]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.exp_pos _).le) (by positivity)

theorem coarse_costs (hn : Wide N) (hs : 0 < σ)
    (hb : ‖plain μ V 0 0‖ ≤ 1/(H)^99)
    (hv : ‖marked μ V 0 0‖ ≤ σ*(1/(H)^25))
    (hz : radiusTime t*‖Z μ V 0‖ ≤ 1/(H)^99)
    (hm : radiusTime t*‖Feed.B μ V 0‖ ≤ σ/(H)^29) (a : RealAxis.HeatSymbol) (r : ℝ) :
    |contact μ a V t| ≤ cornerCost N r t 92 ∧
    |contactMark μ a V t σ| ≤ cornerCost N r t 18 := by
  have hh : 0 < H := by linarith only [hn.2.1]
  have hw := pos t
  have hu := heat_linear a t 0
  constructor
  · have hc := (mul_le_mul hb hz (mul_nonneg hw.le (norm_nonneg _)) (by positivity)).trans
      (corner_constant hn (by decide : 93+100 ≤ 99+99) r t)
    refine (Complex.abs_re_le_norm _).trans (le_trans ?_
      (corner_absorb hn (by decide : 92+1 ≤ 93) (by linarith only [hn.2.1] : 8 ≤ H)))
    simp only [norm_mul,Complex.norm_ofNat]
    linarith only [mul_le_mul_of_nonneg_right hu
      (mul_nonneg (norm_nonneg (plain μ V 0 0)) (norm_nonneg (Z μ V 0))),hc]
  have h₀ : radiusTime t * ‖vertex μ V 0 0 0‖ ≤
      σ*cornerCost N r t 19 + σ*cornerCost N r t 19 := by
    unfold vertex
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) hw.le).trans ?_
    rw [norm_mul,norm_mul,mul_add,mul_left_comm,mul_left_comm (radiusTime t) ‖plain μ V 0 0‖]
    apply add_le_add
    · refine (mul_le_mul hv hz (mul_nonneg hw.le (norm_nonneg _)) (by positivity)).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (corner_constant hn (by decide) r t) hs.le
    refine (mul_le_mul hb hm (mul_nonneg hw.le (norm_nonneg _)) (by positivity)).trans ?_
    rw [div_eq_mul_one_div σ,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (corner_constant hn (by decide) r t) hs.le
  rw [contactMark,abs_div,abs_of_pos hs,div_le_iff₀ hs]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul,norm_mul,Complex.norm_ofNat]
  have he := corner_absorb (r:=r) (t:=t) hn (by decide : 18+1 ≤ 19)
    (by linarith only [hn.2.1] : 16 ≤ H)
  linarith only [mul_le_mul_of_nonneg_right hu (norm_nonneg (vertex μ V 0 0 0)),
    h₀,mul_le_mul_of_nonneg_left he hs.le]

end Critical.Tangent.Cubic.Feed.Scalar
