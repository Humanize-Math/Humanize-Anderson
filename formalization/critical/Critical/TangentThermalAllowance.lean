import Critical.TangentFlowSpaceNumbers

/-! A fourth moment at the one-insertion rate, uniform in the number
of cells in a scale-length path. -/
noncomputable section
namespace Critical.Tangent.Cubic.Warm
open Filter Topology
set_option maxHeartbeats 650000

private theorem thermal_vanish (A : ℝ) (k : ℕ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ n : ℝ in atTop, A*(n^k*Real.exp (-b*n)) ≤ 1/2 := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k:ℝ) b hb).const_mul A
  rw [mul_zero] at ht
  simpa only [Real.rpow_natCast,neg_mul] using
    (ht.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2)))


/-- Two possible active cells, and the loss of the common safe event. -/
theorem marked_exception (K : ℝ) :
    ∀ᶠ A in atTop, ∀ {j : ℝ}, 0 ≤ j → j ≤ K*A →
      j*((2*(A^(0+2:ℕ)+2)+1)^4*Real.exp (-(1/50)*A)) +
      j*((2*(A^(0+2:ℕ)+2)+1)^4*Real.exp (-(1/50)*A)) +
      Real.exp (-(1/50)*A) ≤ Real.exp (-(1/100)*A) := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    thermal_vanish (2*K*7^4+1) 9 (show (0:ℝ) < 1/100 by norm_num)]
    with A ha h j hj hh
  have hp := zero_lt_one.trans_le ha
  have hx : 2*(A^(0+2:ℕ)+2)+1 ≤ 7*A^2 := by
    rw [Nat.zero_add]
    linarith only [one_le_pow₀ ha (n:=2)]
  have he : j*((2*(A^(0+2:ℕ)+2)+1)^4*Real.exp (-(1/50)*A)) ≤
      K*7^4*A^9*Real.exp (-(1/50)*A) :=
    (mul_le_mul hh (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) hx 4) (Real.exp_pos _).le) (by positivity)
        (hj.trans hh)).trans_eq (by ring)
  have he' := le_mul_of_one_le_left (Real.exp_pos (-(1/50)*A)).le (one_le_pow₀ ha (n:=9))
  have h₁ := mul_le_mul_of_nonneg_right h (Real.exp_pos (-(1/100)*A)).le
  rw [show -(1/50)*A = -(1/100)*A + -(1/100)*A by ring,Real.exp_add] at he he' ⊢
  linarith only [he,he',h₁,Real.exp_pos (-(1/100)*A)]

def markedAllowance (A c γ : ℝ) :=
  100*Real.exp A^36*Real.exp (-(γ*A^2))*(5*Real.exp (c*A))

theorem marked_price {γ : ℝ} (hγ : 0 < γ) (c : ℝ) :
    ∀ᶠ A in atTop, ∀ {N g E t H : ℝ}, 1 ≤ N → N ≤ A → 1 ≤ g*A →
      0 ≤ E → E ≤ Real.exp (-(1/100)*A) → 0 < t → t ≤ 1 → 0 ≤ H →
      reach N*H/t^3*E^(1/8:ℝ)+markedAllowance A c γ*H ≤
        (insertionRate N*g^2)*H/t^3/2 := by
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop ((37+c)/γ),
    thermal_vanish 2 6 (show (0:ℝ)<1/800 by norm_num),
    thermal_vanish 1000 5 (show (0:ℝ)<1 by norm_num)]
    with A ha hk h₀ h₁ N g E t H hn hl hg he he' ht ht' hh
  have hp := zero_lt_one.trans_le ha
  have hq := zero_lt_one.trans_le hn
  have hw : reach N ≤ A := (Real.rpow_le_rpow_of_exponent_le hn
    (by norm_num : (1/40000000:ℝ) ≤ 1)).trans (by rw [Real.rpow_one];exact hl)
  have hr : E^(1/8:ℝ) ≤ Real.exp (-(1/800)*A) := by
    refine (Real.rpow_le_rpow he he' (by norm_num : (0:ℝ) ≤ 1/8)).trans_eq ?_
    rw [←Real.exp_mul]
    ring_nf
  have hi : markedAllowance A c γ ≤ 500*Real.exp (-1*A) := by
    unfold markedAllowance
    rw [←Real.exp_nat_mul,show ∀ x y z : ℝ, 100*x*y*(5*z) = 500*(x*y*z) by
      intro x y z; ring,← Real.exp_add,← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    push_cast
    linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hγ).mp hk) hp.le]
  have h₂ : reach N*E^(1/8:ℝ)+markedAllowance A c γ ≤ (A^5)⁻¹/2 := by
    refine le_of_mul_le_mul_left ?_ (show 0 < A^5 by positivity)
    rw [← mul_div_assoc, mul_inv_cancel₀ (by positivity)]
    linarith only [h₀,h₁,mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul hw hr (by positivity) hp.le) hi) (pow_nonneg hp.le 5)]
  have h₃ : (A^5)⁻¹ ≤ insertionRate N*g^2 := by
    have hg' : A⁻¹ ≤ g := (inv_le_iff_one_le_mul₀ hp).mpr hg
    rw [insertionRate,show (A^5)⁻¹ = (A^3)⁻¹*(A⁻¹)^2 by field_simp; ring]
    exact mul_le_mul (inv_anti₀ (by positivity) (pow_le_pow_left₀ hq.le hl 3))
      (pow_le_pow_left₀ (by positivity) hg' 2) (by positivity) (by positivity)
  have h₄ : markedAllowance A c γ*H ≤ markedAllowance A c γ*H/t^3 :=
    le_div_self (by unfold markedAllowance; positivity) (by positivity)
      (pow_le_one₀ ht.le ht')
  refine (add_le_add le_rfl h₄).trans ?_
  have h₅ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (h₂.trans (div_le_div_of_nonneg_right h₃ zero_le_two)) hh) (pow_nonneg ht.le 3)
  refine le_trans (le_of_eq ?_) (h₅.trans_eq ?_) <;> ring

end Critical.Tangent.Cubic.Warm

