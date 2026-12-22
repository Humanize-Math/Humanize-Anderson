import Critical.TransitArcScalarMassBackward
import Critical.TransitArcScalarTailResponse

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


variable {T A C z y : ℝ}

theorem BackwardMass.bulk (h : BackwardMass μ V N σ z y t L)
    (hn : Wide N) (hs : 0 < σ) (hl : ‖L‖ ≤ 1) (hk : 0 ≤ K) (hr : z ≤ r)
    (hy : T-(3/5)*Real.log N ≤ y) (ht : t ≤ y)
    (hm : RealMean μ V)
    (hb : ‖plain μ V 0 0‖ ≤ K/N) (hc : Tracked μ V N σ z t L) :
    Bulk μ V N σ z r T t (12+2*K) := by
  refine ⟨⟨L,hl,hc⟩,?_⟩
  let v := mark μ V σ
  let D := tailWeight N r T t v
  have hp := zero_lt_one.trans_le hn.1
  have hw : 0 < D := tail_positive hp _ _ _ _
  have hh : 1 ≤ H := by linarith only [hn.2.1]
  have h₀ : Real.exp (2*(t-y))*(1/(H)^30) ≤ D := by
    refine le_trans ?_ (tail_transient hp r T t v)
    refine (mul_le_mul_of_nonneg_left (terminal_window hn hy)
      (Real.exp_pos (2*(t-y))).le).trans ?_
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith only [ht]
  have h₁ : cornerCost N z t 14 ≤ D := by
    have hu : 1/(H)^14 ≤ 1 :=
      (one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ hh)).trans (by norm_num)
    refine (mul_le_of_le_one_left (by positivity : 0 ≤ 1/N+Real.exp (z-t)) hu).trans ?_
    unfold D tailWeight
    linarith only [Real.exp_le_exp.mpr (sub_le_sub_right hr t),
      Real.exp_pos ((t-T)/2),abs_nonneg v]
  have h₂ : |v| ≤ D :=
    (le_add_of_nonneg_left (by positivity : 0 ≤ 1/N)).trans (tail_persistent hp r T t _)
  have h₃ : |base μ V| ≤ K*D := by
    have hb' : |base μ V| ≤ K/N := (Complex.abs_re_le_norm _).trans hb
    rw [div_eq_mul_one_div] at hb'
    exact hb'.trans (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right
      (abs_nonneg v)).trans (tail_persistent hp r T t _)) hk)
  let m := radiusTime t*((Feed.B μ V 0).re/σ)
  have hm₀ := mass_tilt_price hl (base μ V) v
  have hm₁ : |m| ≤ (12+2*K)*D := by
    have ha := h.2
    change |m + massTilt (base μ V) v L| ≤ _ at ha
    have he := abs_sub (m+massTilt (base μ V) v L) (massTilt (base μ V) v L)
    rw [add_sub_cancel_right] at he
    linarith only [ha,he,hm₀,h₀,h₁,h₂,h₃]
  have hu : |(Feed.B μ V 0).re| = ‖Feed.B μ V 0‖ := by
    rw [hm 0,Complex.ofReal_re,Complex.norm_real,Real.norm_eq_abs]
  unfold m at hm₁
  rw [abs_mul,abs_of_pos (pos t),abs_div,abs_of_pos hs,hu,← mul_div_assoc,div_le_iff₀ hs] at hm₁
  exact hm₁.trans_eq (mul_comm _ _)

end Critical.Tangent.Cubic.Feed.Scalar
