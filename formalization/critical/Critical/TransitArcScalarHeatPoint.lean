import Critical.TransitArcScalarPayments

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


theorem exp_square {x u : ℝ} (hx : 0 ≤ x) (hu : x ≤ 2*u) :
    x*Real.exp (-u)*(1+4*x) ≤ 68 := by
  have he : x ≤ 4*Real.exp (x/4) := by linarith only [Real.add_one_le_exp (x/4)]
  have he' : 1+4*x ≤ 17*Real.exp (x/4) := by
    linarith only [Real.add_one_le_exp (x/4),hx]
  have hg := mul_le_mul he he' (by positivity) (by positivity)
  have hc : x*(1+4*x) ≤ 68*Real.exp u := by
    refine hg.trans ?_
    rw [mul_mul_mul_comm,← Real.exp_add,show (4:ℝ)*17=68 by norm_num]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hu])) (by norm_num)
  rw [mul_right_comm,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  exact hc

theorem NearHeat.point (hn : Wide N) (h : NearHeat a (4*(H)/N)) (t : ℝ) (k : I) :
    let s := radiusTime t
    ‖coeff a t k - main s k‖*(1+4*(s*frequency k)) ≤ s*(1/(H)^98) := by
  intro s
  have hs : 0 < s := pos t
  have hp := zero_lt_one.trans_le hn.1
  have hh : 0 < H := by linarith only [hn.2.1]
  let D := 4*(H)/N
  have hd : 0 ≤ D := by unfold D;positivity
  let u := a.ω k
  let v := massiveFrequency 1 k
  let x := s*frequency k
  have hf : 0 ≤ frequency k := squareSum_nonneg _
  have hx : 0 ≤ x := mul_nonneg hs.le hf
  have hg : |-s*u - -s*v| ≤ D*x := by
    rw [← mul_sub,abs_mul,abs_neg,abs_of_pos hs]
    exact (mul_le_mul_of_nonneg_left (h k) hs.le).trans_eq (by unfold D x;ring)
  have hu : x ≤ 2*(s*u) := by
    have hh : 1+frequency k ≤ 2*u := a.lower k
    unfold x
    linarith only [mul_le_mul_of_nonneg_left hh hs.le,hs]
  have hv : x ≤ 2*(s*v) := by
    change s*frequency k ≤ 2*(s*(1+frequency k))
    linarith only [hs,mul_nonneg hs.le hf]
  have h₀ : 272*D ≤ 1/(H)^98 := by
    have h₁ : 1088 ≤ H := by linarith only [hn.2.1]
    unfold D
    have hw : (H)^100 = N := hundred hp
    generalize Origin.root N = X at hh h₁ hw ⊢
    subst N
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right h₁ (show 0 ≤ X^99 by positivity)]
  rw [coeff,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  change |2*s*Real.exp (-s*u) - 2*s*Real.exp (-s*v)| * (1+4*x) ≤ _
  rw [← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < 2*s)]
  have hw := (heat_change (-s*u) (-s*v)).trans
    (mul_le_mul_of_nonneg_right hg (by positivity))
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw
    (by positivity : 0 ≤ 2*s)) (by positivity : 0 ≤ 1+4*x)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₀ hs.le)
  rw [neg_mul,neg_mul]
  linarith only [mul_le_mul_of_nonneg_left (add_le_add (exp_square hx hu)
    (exp_square hx hv)) (show 0 ≤ s*D by positivity)]

end Critical.Tangent.Cubic.Feed.Scalar
