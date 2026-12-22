import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Room
set_option maxHeartbeats 420000

open Real

theorem input_tail {N a g d t R r : ℝ} (hn : 2 ≤ N) (hg : 0 ≤ g) (hd : 0 ≤ d)
    (ht : 0 ≤ t) (ha : 0 ≤ a) (hr : 0 < r) (hR : 0 ≤ R)
    (he : Real.exp (-a*(R/r)) ≤ 1/N^12) :
    g*N^2*d*Real.exp (-(6*a)*(R/r))*t +
      Real.exp (-(4*a)*(2*R/r))*(N*(2*(g*N)*d*t)) ≤
      (g/N*d*Real.exp (-(5*a)*(R/r)))*t := by
  have hn' : 1 ≤ N := by linarith only [hn]
  have hN := zero_lt_one.trans_le hn'
  have hu : 3*N^2*Real.exp (-a*(R/r)) ≤ 1/N := by
    refine (mul_le_mul_of_nonneg_left he (by positivity)).trans ?_
    have h₁ : 3 ≤ N^9 := (by norm_num : (3:ℝ) ≤ 2^9).trans
      (pow_le_pow_left₀ (by norm_num) hn 9)
    rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) hN]
    calc
      _ = 3*N^3 := by ring
      _ ≤ N^9*N^3 := mul_le_mul_of_nonneg_right h₁ (by positivity)
      _ = _ := by ring
  have h₀ : Real.exp (-(4*a)*(2*R/r)) ≤ Real.exp (-(6*a)*(R/r)) := by
    rw [Real.exp_le_exp,two_mul,add_div]
    linarith only [mul_nonneg ha (div_nonneg hR hr.le)]
  calc
    _ ≤ g*N^2*d*Real.exp (-(6*a)*(R/r))*t +
        Real.exp (-(6*a)*(R/r))*(N*(2*(g*N)*d*t)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right h₀ (by positivity))
    _ = (3*N^2*Real.exp (-a*(R/r)))*(g*d*Real.exp (-(5*a)*(R/r))*t) := by
      rw [show -(6*a)*(R/r) = -a*(R/r) + -(5*a)*(R/r) by ring,Real.exp_add]
      ring
    _ ≤ (1/N)*(g*d*Real.exp (-(5*a)*(R/r))*t) :=
      mul_le_mul_of_nonneg_right hu (by positivity)
    _ = _ := by ring

end Critical.Shield.Method.Vary.Gauge.Room
