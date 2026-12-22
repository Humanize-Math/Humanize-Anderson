import Critical.TangentFlowSpaceNumbers

/-! The two-point activity budget for a full interval after restart. -/
noncomputable section
namespace Critical.Tangent.Cubic.Warm
open Filter Topology
set_option maxHeartbeats 650000

private theorem interval_vanish (A : ℝ) (k : ℕ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ n : ℝ in atTop, A*(n^k*Real.exp (-b*n)) ≤ 1/2 := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k:ℝ) b hb).const_mul A
  rw [mul_zero] at ht
  simpa only [Real.rpow_natCast,neg_mul] using
    (ht.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2)))


/-- Two possible active cells, and the loss of the common safe event. -/
theorem strip_exception (K : ℝ) :
    ∀ᶠ A in atTop, ∀ {j : ℝ}, 0 ≤ j → j ≤ K*A →
      j*((2*(A^(1+2:ℕ)+2)+1)^4*Real.exp (-(1/50)*A)) +
      j*((2*(A^(1+2:ℕ)+2)+1)^4*Real.exp (-(1/50)*A)) +
      Real.exp (-(1/50)*A) ≤ Real.exp (-(1/100)*A) := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    interval_vanish (2*K*7^4+1) 13 (show (0:ℝ) < 1/100 by norm_num)]
    with A ha h j hj hh
  have hp := zero_lt_one.trans_le ha
  have hx : 2*(A^(1+2:ℕ)+2)+1 ≤ 7*A^3 := by
    rw [show 1+2=3 by decide]
    linarith only [one_le_pow₀ ha (n:=3)]
  have he : j*((2*(A^(1+2:ℕ)+2)+1)^4*Real.exp (-(1/50)*A)) ≤
      K*7^4*A^13*Real.exp (-(1/50)*A) :=
    (mul_le_mul hh (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) hx 4) (Real.exp_pos _).le) (by positivity)
        (hj.trans hh)).trans_eq (by ring)
  have he' := le_mul_of_one_le_left (Real.exp_pos (-(1/50)*A)).le (one_le_pow₀ ha (n:=13))
  have h₁ := mul_le_mul_of_nonneg_right h (Real.exp_pos (-(1/100)*A)).le
  rw [show -(1/50)*A = -(1/100)*A + -(1/100)*A by ring,Real.exp_add] at he he' ⊢
  linarith only [he,he',h₁,Real.exp_pos (-(1/100)*A)]


def stripAllowance (A c γ : ℝ) :=
  385*Real.exp A^37*Real.exp (-(γ*A^2))*(5*Real.exp (c*A))

theorem strip_budget {γ : ℝ} (hγ : 0 < γ) (c : ℝ) :
    ∀ᶠ A in atTop, ∀ {N E H t : ℝ}, 1 ≤ N → 0 ≤ E → E ≤ Real.exp (-(1/100)*A) →
    0 ≤ H → 0 < t → t ≤ 1 →
    (reach N*H/t^3/16 + stripAllowance A c γ*H) +
      (Real.exp (A/2000)*H/t^3)*E^(1/(8:ℝ)-1/16) ≤ reach N*H/t^3/4 := by
  filter_upwards [eventually_ge_atTop (0:ℝ),eventually_ge_atTop ((38+c)/γ),
    interval_vanish (16*1925) 0 (show (0:ℝ) < 1 by norm_num),
    interval_vanish 16 0 (show (0:ℝ) < 1/8000 by norm_num)]
    with A ha hk h₀ h₁ N E H t hn he he' hH ht ht'
  simp only [pow_zero,one_mul] at h₀ h₁
  have hw : 1 ≤ reach N := Real.one_le_rpow hn (by norm_num)
  have he'' : Real.exp (A/2000)*E^(1/(8:ℝ)-1/16) ≤ 1/16 := by
    refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow he he'
      (by norm_num : (0:ℝ) ≤ 1/8-1/16)) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_mul,← Real.exp_add,show A/2000+(-(1/100)*A)*(1/8-1/16) = -(1/8000)*A by ring]
    linarith only [h₁]
  have hs : stripAllowance A c γ ≤ 1/16 := by
    unfold stripAllowance
    rw [← Real.exp_nat_mul,show ∀ x y z : ℝ, 385*x*y*(5*z) = 1925*(x*y*z) by
      intro x y z; ring,← Real.exp_add,← Real.exp_add]
    refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (show _ ≤ -1*A from ?_))
      (by norm_num : (0:ℝ) ≤ 1925)).trans (by linarith only [h₀])
    push_cast
    linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hγ).mp hk) ha]
  have h₂ : stripAllowance A c γ*H ≤ reach N*H/t^3/16 := by
    refine (mul_le_mul_of_nonneg_right hs hH).trans ?_
    have h₃ : H ≤ reach N*H/t^3 := (le_mul_of_one_le_left hH hw).trans (le_div_self
      (by unfold reach; positivity) (by positivity) (pow_le_one₀ ht.le ht'))
    linarith only [h₃]
  have h₄ : Real.exp (A/2000)*H/t^3*E^(1/(8:ℝ)-1/16) ≤ reach N*H/t^3/16 := by
    have hh := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (he''.trans (div_le_div_of_nonneg_right hw (by norm_num))) hH) (pow_nonneg ht.le 3)
    refine le_trans (le_of_eq ?_) (hh.trans_eq ?_) <;> ring
  have hp : 0 ≤ reach N*H/t^3 := by unfold reach; positivity
  linarith only [h₂,h₄,hp]

end Critical.Tangent.Cubic.Warm
