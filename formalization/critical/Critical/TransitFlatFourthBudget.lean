import Critical.ResetRMSBound

noncomputable section
namespace Critical.Shield.Reset
open Filter Topology
set_option maxHeartbeats 370000

private theorem growth {C c d : ℝ} (D : ℝ) (hC : 0 ≤ C) (hc : 0 < c) (hd : d < c) :
    ∀ᶠ A in atTop, ∀ n : ℝ, 0 ≤ n → n ≤ A →
      C*n^4+D*Real.exp (d*A) ≤ Real.exp (c*A) := by
  have hp := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 4 c hc).const_mul C
  have he := (Real.tendsto_exp_atBot.comp
    (tendsto_id.const_mul_atTop_of_neg (sub_neg.mpr hd))).const_mul D
  rw [mul_zero] at hp he
  filter_upwards [(hp.add he).eventually
    (ge_mem_nhds (show (0:ℝ)+0 < 1 by norm_num))] with A h n hn hu
  change C*(A^(4:ℝ)*Real.exp (-c*A))+D*Real.exp ((d-c)*A) ≤ 1 at h
  have hh := mul_le_mul_of_nonneg_right h (Real.exp_pos (c*A)).le
  have h₀ : A^(4:ℝ) = A^4 := by exact_mod_cast Real.rpow_natCast A 4
  rw [h₀,add_mul,mul_assoc,mul_assoc (A^4),← Real.exp_add,neg_mul,neg_add_cancel,
    Real.exp_zero,mul_one,mul_assoc D,← Real.exp_add,
    show (d-c)*A+c*A = d*A by ring,one_mul] at hh
  exact (add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn hu 4) hC) le_rfl).trans hh

theorem smoothed_fourth_budget {β : ℝ} (hp : 0 < β) (hb : β ≤ 1/100) :
    ∀ᶠ A in atTop, ∀ n : ℝ, 0 ≤ n → n ≤ A →
      (heat_rms.choose*n^4+25^4*Real.exp (β*A/200))^4 +
      Real.exp (-8*A)*(heat_rms.choose*n^4+(2/β)^2/Real.exp (-2*β*A)^2)^4 ≤
      Real.exp (β/8*A)^2 := by
  have hC := heat_rms.choose_spec.1
  filter_upwards [growth (25^4) hC (show 0 < β/32 by positivity)
      (show β/200 < β/32 by linarith),
    growth ((2/β)^2) hC zero_lt_one (show 4*β < 1 by linarith),
    eventually_ge_atTop (8/β)] with A hg he ha n hn hu
  have ha' : 0 ≤ A := le_trans hn hu
  have ho : β*A/200 = β/200*A := by ring
  have hh : (2/β)^2/Real.exp (-2*β*A)^2 = (2/β)^2*Real.exp (4*β*A) := by
    rw [div_eq_mul_inv ((2/β)^2),← Real.exp_nat_mul,← Real.exp_neg]
    push_cast
    ring_nf
  rw [ho,hh]
  refine (add_le_add (pow_le_pow_left₀ (by positivity) (hg n hn hu) 4)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (he n hn hu) 4)
      (Real.exp_pos _).le)).trans ?_
  rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add]
  push_cast
  let z := β/8*A
  have hz : 1 ≤ z := by unfold z; linarith only [(div_le_iff₀ hp).mp ha]
  rw [show 4*(β/32*A) = z by unfold z; ring,show 2*(β/8*A) = z+z by unfold z; ring,
    Real.exp_add z z]
  have hq : 2 ≤ Real.exp z := le_trans (by linarith only [hz]) (Real.add_one_le_exp _)
  have hl : Real.exp (-8*A+4*(1*A)) ≤ Real.exp z :=
    Real.exp_le_exp.mpr (by linarith only [ha',hz])
  exact (add_le_add le_rfl hl).trans ((two_mul _).ge.trans
    (mul_le_mul_of_nonneg_right hq (Real.exp_pos _).le))

end Critical.Shield.Reset
