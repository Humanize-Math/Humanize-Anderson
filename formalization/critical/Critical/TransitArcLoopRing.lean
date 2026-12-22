import Critical.TransitArcLoopCorrection
import Critical.TransitArcLoopReflected

noncomputable section
namespace Critical.Tangent.Cubic.Feed
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol} {V : Channels Ω}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)




open Warm (shade shade_pos shade_weight veil veil_pos anySlot slots all_routes)
variable {D g H : ℝ}
local notation "s" => radiusTime t

open Warm (ThirdMoment angular angular_interpolate)
variable {U : Warm.Tap → Slot Ω} {N σ r : ℝ} {k : I}
local notation "R" => Origin.root N


def turn (μ : Measure Ω) (a : RealAxis.HeatSymbol) (t : ℝ) (V : Channels Ω) (k l : I) :=
  rotation a t (variation μ V) k l + rotation a t (variation μ V) (-k) l -
    2*rotation a t (variation μ V) 0 l

variable {Y : ℝ → Channels Ω}

theorem Loops.turn_series (h : Loops μ a t Y) (k l : I) :
    HasSum (fun j => coeff a t j * turnGap μ (Y t) k l j) (turn μ a t (Y t) k l) := by
  refine ((((h.tangent k l).series.hasSum.add (h.tangent (-k) l).series.hasSum).sub
    ((h.tangent 0 l).series.hasSum.mul_left 2))).congr_fun ?_
  intro j
  unfold turnGap
  ring

theorem turn_bound {l : I} (h : Loops μ a t Y) (hn : Wide N) (hs : 0 < σ)
    (hf : ∀ j, damping (s) j * (damping (s) l * ‖turnGap μ (Y t) k l j‖) ≤
      2 * angularCost N σ r t * (s)^2) :
    ‖turn μ a t (Y t) k l‖ ≤ limitAt N (packet N σ) r t l/32 := by
  have hp := zero_lt_one.trans_le hn.1
  have hh : 1 ≤ R := by linarith only [hn.2.1]
  have hr := zero_lt_one.trans_le hh
  have ht := pos t
  have ha : 0 ≤ angularCost N σ r t := by unfold angularCost;positivity
  have he := (h.turn_series k l).mul_left (damping (s) l : ℂ)
  simp only [mul_left_comm (↑(damping (s) l)) (coeff _ _ _)] at he
  have hw := (weight_pos ht l).le
  have hu := trace_bound (by positivity : 0 ≤ 2*angularCost N σ r t * weight (s) l) he
    (fun j => by
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (damping_pos _ _).le]
      refine (hf j).trans ?_
      rw [mul_assoc (2*angularCost N σ r t) (weight _ _),sq]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (warm_small ht.le l)
        (warm_small ht.le j) ht.le hw) (by positivity))
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (damping_pos _ _).le] at hu
  rw [limitAt,div_right_comm,le_div_iff₀ (damping_pos _ _),mul_comm ‖turn _ _ _ _ _ _‖]
  refine hu.trans ?_
  rw [angularCost_eq hp,← mul_assoc, mul_div_right_comm]
  apply mul_le_mul_of_nonneg_right _ hw
  have hc : 32*(128*Stay.traceMass*2) ≤ (R)^3 := by
    have hl : 32 ≤ (R)^2 := (show 32 ≤ R by linarith only [hn.2.1]).trans (le_self_pow₀ hh (by decide))
    have hx := mul_le_mul hl hn.2.2 (mul_nonneg (by norm_num) Stay.traceMass_nonneg) (sq_nonneg _)
    linarith only [hx]
  have hd : 0 ≤ pairSize N (packet N σ) r t := by unfold pairSize packet;positivity
  rw [← mul_assoc,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith only [mul_le_mul_of_nonneg_right hc hd]

end Critical.Tangent.Cubic.Feed
