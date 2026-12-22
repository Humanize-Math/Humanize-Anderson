import Critical.AlarmPriorPeel

/-! The two boundary layers in Appendix A have bounded total cost on
every prefix. Include also an arbitrary finite collection of jumps. -/
noncomputable section
namespace Critical.Shield
open MeasureTheory Real

def arcEnvelope (L H a b z : ℝ) :=
  H/L + H * exp (-(z-a)) + H * exp (-(b-z))

theorem arcEnvelope_integral {L H a b : ℝ} (hl : 0 < L) (hh : 0 ≤ H)
    (hab : a ≤ b) (hlen : b-a ≤ 2*L) :
    (∫ z in a..b, arcEnvelope L H a b z) ≤ 4*H := by
  let F : ℝ → ℝ := fun z => H/L*z - H*exp (-(z-a)) + H*exp (-(b-z))
  have hd (z : ℝ) : HasDerivAt F (arcEnvelope L H a b z) z := by
    have d := (((hasDerivAt_id' z).const_mul (H/L)).sub
      (((hasDerivAt_id' z).sub_const a).neg.exp.const_mul H)).add
        (((hasDerivAt_id' z).const_sub b).neg.exp.const_mul H)
    unfold F arcEnvelope
    convert d using 1
    ring
  have hc : Continuous (arcEnvelope L H a b) := by unfold arcEnvelope; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (show Continuous F from continuous_iff_continuousAt.mpr fun z => (hd z).continuousAt).continuousOn
    (fun z _ => hd z) (hc.intervalIntegrable a b)]
  simp only [F,sub_self,neg_zero,exp_zero]
  have h := mul_le_mul_of_nonneg_left hlen (div_nonneg hh hl.le)
  rw [show H/L*(2*L) = 2*H by field_simp; ring] at h
  linarith [mul_nonneg hh (exp_pos (-(b-a))).le]

theorem arcEnvelope_total {L H K a b : ℝ} {n : ℕ} (f : ℝ → ℝ) (jump : ℕ → ℝ)
    (hl : 0 < L) (hh : 0 ≤ H) (hab : a ≤ b) (hlen : b-a ≤ 2*L)
    (hi : IntervalIntegrable (fun z => |f z|) volume a b)
    (hf : ∀ z ∈ Set.Icc a b, |f z| ≤ arcEnvelope L (H/L) a b z)
    (hn : (n : ℝ) ≤ K*L) (hj : ∀ i < n, |jump i| ≤ H/L^2) :
    (∫ z in a..b, |f z|) + ∑ i ∈ Finset.range n, |jump i| ≤ (4+K)*H/L := by
  have hc : Continuous (arcEnvelope L (H/L) a b) := by unfold arcEnvelope; fun_prop
  have hg := (intervalIntegral.integral_mono_on hab hi (hc.intervalIntegrable a b) hf).trans
    (arcEnvelope_integral hl (div_nonneg hh hl.le) hab hlen)
  have he : (∑ i ∈ Finset.range n, |jump i|) ≤ (n:ℝ)*(H/L^2) := by
    simpa using Finset.sum_le_sum (s := Finset.range n)
      (g := fun _ => H/L^2) (f := fun i => |jump i|) (fun i hi => hj i (Finset.mem_range.mp hi))
  refine (add_le_add hg (he.trans (mul_le_mul_of_nonneg_right hn (by positivity)))).trans ?_
  apply le_of_eq
  field_simp
  ring

end Critical.Shield
