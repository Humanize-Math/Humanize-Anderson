import Critical.SpatialRestartTiltBands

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

theorem shade_mono (k : I) (h : t ≤ u) : shade (radiusTime u) k ≤ shade (radiusTime t) k := by
  have hr : radiusTime t ≤ radiusTime u := pow_le_pow_left₀ (Real.exp_pos _).le
    (Real.exp_le_exp.mpr h) _
  rw [shade_formula,shade_formula,Real.exp_le_exp]
  exact div_le_div_of_nonneg_right
    (neg_le_neg (mul_le_mul_of_nonneg_right hr (squareSum_nonneg _))) (by norm_num)

theorem transport (k : I) (ht : t ≤ u-1) :
    shade (radiusTime u) k * (radiusTime t*frequency k) ≤
      shade (radiusTime t) k * (32*Real.exp (2*(t-u))) := by
  let s := radiusTime t
  let S := radiusTime u
  let F := frequency k
  have hf : 0 ≤ F := squareSum_nonneg _
  have hs : s = S*Real.exp (2*(t-u)) := by
    unfold s S radiusTime
    rw [sq,sq,← Real.exp_add,← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  have hm : 2*s ≤ S := by
    rw [hs,mul_left_comm]
    have hh : 2*Real.exp (2*(t-u)) ≤ 1 := by
      rw [show 2*(t-u) = -(2*(u-t)) by ring,Real.exp_neg,← div_eq_mul_inv,
        div_le_iff₀ (Real.exp_pos _)]
      linarith only [Real.add_one_le_exp (2*(u-t)),ht]
    exact mul_le_of_le_one_right (pos u).le hh
  have hw : S*F ≤ 32*Real.exp (-(s*F)/16 - (-(S*F)/16)) := by
    linarith only [Real.add_one_le_exp (-(s*F)/16 - (-(S*F)/16)),
      mul_le_mul_of_nonneg_right hm hf]
  rw [Real.exp_sub] at hw
  change shade S k * (s*F) ≤ shade s k * _
  rw [shade_formula,shade_formula]
  have hh : Real.exp (-(S*F)/16) * (S*F) ≤ 32*Real.exp (-(s*F)/16) := by
    rw [← mul_div_assoc,le_div_iff₀ (Real.exp_pos _)] at hw
    exact (mul_comm _ _).le.trans hw
  calc
    _ = (Real.exp (-(S*F)/16)*(S*F))*Real.exp (2*(t-u)) := by rw [hs];ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le).trans_eq (by ring)

theorem dampen (ht : t ≤ u-1) {C : ℝ} (hc : 0 ≤ C) {x : ℂ}
    (h : shade (radiusTime t) k*‖x‖ ≤ C * (radiusTime t*frequency k)) :
    shade (radiusTime u) k*‖x‖ ≤ 32*C*Real.exp (2*(t-u)) := by
  apply le_of_mul_le_mul_left _ (shade_pos (radiusTime t) k)
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left h (shade_pos _ _).le).trans
    ((mul_left_comm _ _ _).le.trans ((mul_le_mul_of_nonneg_left
      (transport k ht) hc).trans_eq (by ring)))

theorem recent (hn : Wide N) {n : ℕ} (ht : u - n*Real.log (H) ≤ t) :
    Real.exp (r-t) ≤ (H)^n*Real.exp (r-u) := by
  have hh : 0 < H := by linarith only [hn.2.1]
  rw [← Real.exp_log hh] at ht ⊢
  rw [Real.log_exp] at ht
  rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
  linarith only [ht]

theorem remote (hn : Wide N) {n : ℕ} (ht : t ≤ u - n*Real.log (H)) :
    Real.exp (2*(t-u)) ≤ 1/(H)^(2*n) := by
  have hh : 0 < H := by linarith only [hn.2.1]
  rw [← Real.exp_log hh] at ht ⊢
  rw [Real.log_exp] at ht
  rw [one_div,← Real.exp_nat_mul,← Real.exp_neg,Real.exp_le_exp]
  push_cast
  linarith only [ht]

end Tilt
end Critical.Tangent.Cubic.Feed.Scalar

