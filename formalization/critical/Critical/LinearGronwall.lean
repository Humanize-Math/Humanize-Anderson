import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Scalar linear variation on one smooth arc of Section 8

Use the primitive of the actual varying variance as the exponent in
the integrating factor. The remainder is charged by its integral only,
so later subdivision does not require any pointwise bound on it.
-/

noncomputable section
namespace Critical.LinearFlow
open Set MeasureTheory
set_option maxHeartbeats 600000

variable {a t d e B K : ℝ} {b v R : ℝ → ℝ}

private def rate (d a : ℝ) (b : ℝ → ℝ) (x : ℝ) : ℝ :=
  2*d*(∫ s in a..x, b s)

private theorem rate_cont (hat : a ≤ t) (hb : ContinuousOn b (Icc a t)) :
    ContinuousOn (rate d a b) (Icc a t) := by
  have hc : ContinuousOn (fun x => ∫ s in a..x, b s) (Icc a t) := by
    rw [← uIcc_of_le hat]
    exact intervalIntegral.continuousOn_primitive_interval'
      (hb.intervalIntegrable_of_Icc hat) left_mem_uIcc
  exact continuousOn_const.mul hc

private theorem rate_deriv (hb : ContinuousOn b (Icc a t)) {x : ℝ} (hx : x ∈ Ioo a t) :
    HasDerivAt (rate d a b) (2*d*b x) x := by
  have hi := (hb.mono (Icc_subset_Icc_right hx.2.le)).intervalIntegrable_of_Icc
    (μ := volume) hx.1.le
  have hn := Icc_mem_nhds hx.1 hx.2
  have hm := hb.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x (μ := volume)
  rw [nhdsWithin_eq_nhds.mpr hn] at hm
  exact (intervalIntegral.integral_hasDerivAt_right hi hm (hb.continuousAt hn)).const_mul _

private theorem weight_small (hd : 0 < d)
    (hB : ∀ s ∈ Icc a t, 0 < b s ∧ b s ≤ B) {x : ℝ} (hx : x ∈ Icc a t) :
    Real.exp (-rate d a b x) ≤ 1 := by
  rw [Real.exp_le_one_iff,neg_nonpos]
  exact mul_nonneg (by positivity : 0 ≤ 2*d) (intervalIntegral.integral_nonneg hx.1
    (fun s hs => (hB s ⟨hs.1,hs.2.trans hx.2⟩).1.le))

private theorem rate_le (hat : a ≤ t) (hd : 0 < d) (hb : ContinuousOn b (Icc a t))
    (hB : ∀ s ∈ Icc a t, 0 < b s ∧ b s ≤ B) :
    rate d a b t ≤ 2*d*B*(t-a) := by
  have hm := intervalIntegral.integral_mono_on hat (hb.intervalIntegrable_of_Icc
    (μ := volume) hat) (g := fun _ => B) intervalIntegrable_const
    (fun s hs => (hB s hs).2)
  rw [intervalIntegral.integral_const,smul_eq_mul] at hm
  exact (mul_le_mul_of_nonneg_left hm (show 0 ≤ 2*d by positivity)).trans_eq (by ring)

/-- Gronwall for the varying covariance. One-sided endpoint derivatives are
unnecessary when the arc is continuous up to its two ends. -/
theorem gronwall_open (hat : a ≤ t) (hd : 0 < d) (he : |e| ≤ K)
    (hb : ContinuousOn b (Icc a t)) (hr : ContinuousOn R (Icc a t))
    (hB : ∀ s ∈ Icc a t, 0 < b s ∧ b s ≤ B)
    (hc : ContinuousOn v (Icc a t))
    (hv : ∀ s ∈ Ioo a t, HasDerivAt v (2*d*b s*v s + e*(b s)^2 + R s) s) :
    |v t| ≤ Real.exp (2*d*B*(t-a))*(|v a|+K*B^2*(t-a)+∫ s in a..t, |R s|) := by
  let w := fun x => Real.exp (-rate d a b x)
  let f := fun x => w x * v x
  let g := fun x => w x * (e*(b x)^2 + R x)
  have hw : ContinuousOn w (Icc a t) := (rate_cont (d := d) hat hb).neg.rexp
  have hg : ContinuousOn g (Icc a t) :=
    hw.mul ((continuousOn_const.mul (hb.pow 2)).add hr)
  have hf (x : ℝ) (hx : x ∈ Ioo a t) : HasDerivAt f (g x) x := by
    have hh := ((rate_deriv (d := d) hb hx).neg.exp).mul (hv x hx)
    convert hh using 1
    unfold g w
    ring
  have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hat
    (show ContinuousOn f (Icc a t) from hw.mul hc) hf
    (hg.intervalIntegrable_of_Icc (μ := volume) hat)
  have hbound (x : ℝ) (hx : x ∈ Icc a t) : |g x| ≤ K*B^2 + |R x| := by
    rw [show g x = w x * (e*(b x)^2 + R x) from rfl,abs_mul,
      abs_of_pos (show 0 < w x from Real.exp_pos _)]
    refine (mul_le_of_le_one_left (abs_nonneg _) (weight_small hd hB hx)).trans
      ((abs_add_le _ _).trans (add_le_add ?_ le_rfl))
    rw [abs_mul,abs_of_nonneg (sq_nonneg (b x))]
    exact mul_le_mul he (pow_le_pow_left₀ (hB x hx).1.le (hB x hx).2 2)
      (sq_nonneg _) ((abs_nonneg _).trans he)
  have hi : IntervalIntegrable (fun _ => K*B^2) volume a t := intervalIntegrable_const
  have hj := hr.abs.intervalIntegrable_of_Icc (μ := volume) hat
  have hdiff : |f t - f a| ≤ K*B^2*(t-a)+∫ s in a..t, |R s| := by
    rw [← hft]
    refine (intervalIntegral.abs_integral_le_integral_abs hat).trans
      ((intervalIntegral.integral_mono_on hat (hg.abs.intervalIntegrable_of_Icc hat)
        (hi.add hj) hbound).trans_eq ?_)
    rw [intervalIntegral.integral_add hi hj,intervalIntegral.integral_const,smul_eq_mul,
      mul_comm (t-a)]
  have hw₀ : f a = v a := by simp [f,w,rate]
  have hw₁ := (abs_sub_abs_le_abs_sub (f t) (f a)).trans hdiff
  rw [hw₀] at hw₁
  have hfinal : |f t| ≤ |v a|+K*B^2*(t-a)+∫ s in a..t, |R s| := by
    linarith only [hw₁]
  calc
    |v t| = Real.exp (rate d a b t)*|f t| := by
      unfold f w
      rw [abs_mul,abs_of_pos (Real.exp_pos _),Real.exp_neg,← mul_assoc,
        mul_inv_cancel₀ (Real.exp_pos _).ne',one_mul]
    _ ≤ _ := mul_le_mul (Real.exp_le_exp.mpr (rate_le hat hd hb hB)) hfinal
      (abs_nonneg _) (Real.exp_pos _).le

/-- Smooth closed-arc version of the linearized variance estimate (linode). -/
theorem gronwall (hat : a ≤ t) (hd : 0 < d) (he : |e| ≤ K)
    (hb : ContinuousOn b (Icc a t)) (hr : ContinuousOn R (Icc a t))
    (hB : ∀ s ∈ Icc a t, 0 < b s ∧ b s ≤ B)
    (hv : ∀ s ∈ Icc a t, HasDerivAt v (2*d*b s*v s + e*(b s)^2 + R s) s) :
    |v t| ≤ Real.exp (2*d*B*(t-a))*(|v a|+K*B^2*(t-a)+∫ s in a..t, |R s|) :=
  gronwall_open hat hd he hb hr hB (HasDerivAt.continuousOn hv)
    (fun s hs => hv s (Ioo_subset_Icc_self hs))

end Critical.LinearFlow

