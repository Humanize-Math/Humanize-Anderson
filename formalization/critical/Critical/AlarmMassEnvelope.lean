import Critical.AlarmMassRun
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The two transient pieces in the covariance equation are measured
from the ends of the entire prefix, not reset at every mesh point. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass
open Finset Set MeasureTheory

set_option maxHeartbeats 560000

namespace Run
variable {A q : ℝ} (r : Run A q)

def envelope (H L t : ℝ) :=
  H/L + H * Real.exp (-(t-r.time 0)) + H * Real.exp (-(r.time r.n-t))

def primitive (H L t : ℝ) :=
  H/L*t - H * Real.exp (-(t-r.time 0)) + H * Real.exp (-(r.time r.n-t))

theorem primitive_deriv (H L t : ℝ) :
    HasDerivAt (r.primitive H L) (r.envelope H L t) t := by
  have ha := (hasDerivAt_id' t).const_mul (H/L)
  have hl := ((hasDerivAt_id' t).sub_const (r.time 0)).neg.exp
  have hr := ((hasDerivAt_id' t).const_sub (r.time r.n)).neg.exp
  convert (ha.sub (hl.const_mul H)).add (hr.const_mul H) using 1
  unfold envelope
  ring

structure Costs (H L : ℝ) : Prop where
  start : |r.start 0 - q| ≤ H
  insertion : ∀ i < r.n, r.jump i ≤ H/L
  remainder : ∀ i < r.n, ∀ t ∈ Icc (r.time i) (r.time (i+1)),
    |r.E i t| ≤ r.envelope H L t

namespace Costs
variable {r} {H L : ℝ} (h : r.Costs H L)
include h

theorem step (i : ℕ) (hi : i < r.n) :
    r.error i ≤ r.primitive H L (r.time (i+1)) - r.primitive H L (r.time i) := by
  have hc : Continuous (r.envelope H L) := by
    unfold envelope
    fun_prop
  have hx := (r.smooth i hi).ordered
  have hu := hc.intervalIntegrable (r.time i) (r.time (i+1)) (μ := volume)
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => r.primitive_deriv H L t) hu]
  exact intervalIntegral.integral_mono_on hx
    ((r.smooth i hi).error.abs.intervalIntegrable_of_Icc hx) hu (h.remainder i hi)

theorem bound {K : ℝ} (hL : 0 < L)
    (ht : r.time r.n - r.time 0 ≤ 2*L) (hn : (r.n : ℝ) ≤ K*L) :
    r.total ≤ (5+K)*H := by
  have hp := (abs_nonneg _).trans h.start
  let f := fun j => r.primitive H L (r.time j)
  have hs : r.total ≤ H + ∑ j ∈ range r.n, (f (j+1) - f j + H/L) := by
    refine add_le_add h.start (sum_le_sum ?_)
    intro i hi
    exact add_le_add (h.step i (mem_range.mp hi)) (h.insertion i (mem_range.mp hi))
  rw [sum_add_distrib,sum_range_sub f,sum_const,card_range,nsmul_eq_mul] at hs
  have hj : (r.n:ℝ)*(H/L) ≤ K*H :=
    (mul_le_mul_of_nonneg_right hn (div_nonneg hp hL.le)).trans_eq (by field_simp; ring)
  have hw : H/L*(r.time r.n-r.time 0) ≤ 2*H :=
    (mul_le_mul_of_nonneg_left ht (div_nonneg hp hL.le)).trans_eq (by field_simp; ring)
  have hv := mul_nonneg hp (Real.exp_pos (-(r.time r.n-r.time 0))).le
  unfold f primitive at hs
  simp only [sub_self,neg_zero,Real.exp_zero,mul_one] at hs
  linarith only [hs,hj,hw,hv]

end Costs
end Run
end Critical.Shield.Alarm.Mass
