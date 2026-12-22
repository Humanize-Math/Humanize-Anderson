import Critical.TangentFlowSpaceNumbers

/-! A fourth moment at the one-insertion rate, uniform in the number
of cells in a scale-length path. -/
noncomputable section
namespace Critical.Tangent.Cubic.Warm
open Filter Topology
set_option maxHeartbeats 650000

private theorem pulse_vanish (A : ℝ) (k : ℕ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ n : ℝ in atTop, A*(n^k*Real.exp (-b*n)) ≤ 1/2 := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k:ℝ) b hb).const_mul A
  rw [mul_zero] at ht
  simpa only [Real.rpow_natCast,neg_mul] using
    (ht.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2)))


theorem quiet_limit {c β : ℝ} (hc : 0 < c) (hb : 0 < β) (C K : ℝ) :
    ∀ᶠ A in atTop, ∀ {N g j E : ℝ}, 1 ≤ N → N ≤ A → 1 ≤ g*A →
      0 ≤ j → j ≤ K*A → E ≤ j*((2*(A^(0+2:ℕ)+2)+1)^4*Real.exp (-β*A)) →
      C^4*(E + Real.exp (-(c*A^2))^4) ≤ (insertionRate N*g^2*g/2)^4 := by
  filter_upwards [eventually_ge_atTop (1:ℝ),pulse_vanish (16*C^4*K*7^4) 33 hb,
    pulse_vanish (16*C^4) 24 hc] with A ha h₁ h₂
  intro N g j E hn hl hg hj hk he
  have hp := zero_lt_one.trans_le ha
  have hx : 2*(A^(0+2:ℕ)+2)+1 ≤ 7*A^2 := by
    rw [Nat.zero_add]
    linarith only [one_le_pow₀ ha (n:=2)]
  have he' : E ≤ K*7^4*(A^9*Real.exp (-β*A)) :=
    he.trans ((mul_le_mul hk (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) hx 4) (Real.exp_pos _).le) (by positivity)
        (hj.trans hk)).trans_eq (by ring))
  have hs : Real.exp (-(c*A^2))^4 ≤ Real.exp (-c*A) := by
    rw [← Real.exp_nat_mul,Real.exp_le_exp]
    push_cast
    have hh : A ≤ A^2 := by nlinarith only [ha]
    linarith only [mul_le_mul_of_nonneg_left hh hc.le,mul_nonneg hc.le hp.le]
  have hi : C^4*(E+Real.exp (-(c*A^2))^4) ≤ ((A^6)⁻¹/2)^4 := by
    refine le_of_mul_le_mul_left ?_ (show 0 < 16*A^24 by positivity)
    rw [show 16*A^24*((A^6)⁻¹/2)^4 = 1 by field_simp; ring]
    linarith only [mul_le_mul_of_nonneg_left he' (by positivity : 0 ≤ C^4*A^24),
      mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ C^4*A^24),h₁,h₂]
  refine hi.trans (pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_right ?_ zero_le_two) 4)
  have hg' : A⁻¹ ≤ g := (inv_le_iff_one_le_mul₀ hp).mpr hg
  rw [insertionRate]
  have hh : 0 < N := zero_lt_one.trans_le hn
  calc
    (A^6)⁻¹ = (A^3)⁻¹*(A⁻¹)^2*A⁻¹ := by field_simp; ring
    _ ≤ _ := mul_le_mul
      (mul_le_mul (inv_anti₀ (by positivity) (pow_le_pow_left₀ hh.le hl 3))
        (pow_le_pow_left₀ (by positivity) hg' 2) (by positivity) (by positivity))
      hg' (by positivity) (by positivity)

end Critical.Tangent.Cubic.Warm

