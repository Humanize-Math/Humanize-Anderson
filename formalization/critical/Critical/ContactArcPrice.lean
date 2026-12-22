import Critical.SeedScale

/-! Initial height in units of the squared coupling. The bound is
independent of the strip, clipping constant and reference matrix. -/
noncomputable section
namespace Critical.Seed
open Filter PAM4D FixedMass

variable {L B β J C g D : ℝ} {i : Cutoff}

theorem micro_size (hl : 0 ≤ L) (hb : 0 < B) (i : Cutoff) :
    micro L B i / i.ε^2 ≤ 1 := by
  rw [← mul_one_div,inv_sq,micro,div_mul_eq_mul_div,← Real.exp_add]
  have hh : -2*((⌊i.length⌋₊:ℝ)+1) + 2*i.length ≤ 0 := by
    linarith only [Nat.lt_floor_add_one i.length]
  exact (div_le_self (Real.exp_pos _).le (by linarith only [hl,hb] :
    1 ≤ 8*(L+B+1))).trans (Real.exp_le_one_iff.mpr hh)

theorem seed_charge (hl : 0 ≤ L) (hb : 0 < B) (hd : 0 < β)
    (hc : |C| ≤ L/i.ε^2) (hm : |C| ≤ J*g^2/i.ε^2) :
    let τ := micro L B i
    τ * |C| + τ * (τ/β) * (g^2*(D/i.ε^2)^2+C^2) ≤ (J+(D^2+J)/β)*g^2 := by
  intro τ
  have hp := micro_pos hl hb i
  have hu : τ * |C| ≤ 1 := by
    have hh := micro_bound hl hb i
    exact (mul_le_mul_of_nonneg_left (hc.trans (le_add_of_nonneg_right
      (div_nonneg hb.le (sq_nonneg _)))) hp.le).trans (hh.trans (by norm_num))
  have hs : τ * |C| ≤ J*g^2 := by
    have hj : 0 ≤ J*g^2 := (mul_nonneg (abs_nonneg C) (sq_nonneg _)).trans
      ((le_div_iff₀ (sq_pos_of_pos i.positive)).mp hm)
    refine (mul_le_mul_of_nonneg_left hm hp.le).trans ?_
    rw [← mul_div_assoc,mul_comm τ,mul_div_assoc]
    exact mul_le_of_le_one_right hj (micro_size hl hb i)
  have he : (τ*|C|)^2 ≤ J*g^2 :=
    (pow_le_of_le_one (mul_nonneg hp.le (abs_nonneg _)) hu (by decide : (2:ℕ) ≠ 0)).trans hs
  have h₁ : (τ/i.ε^2)^2 ≤ 1 := pow_le_one₀ (div_nonneg hp.le (sq_nonneg _))
    (micro_size hl hb i)
  have h₂ := mul_le_of_le_one_left (mul_nonneg (sq_nonneg D) (sq_nonneg g)) h₁
  rw [mul_pow,sq_abs] at he
  rw [add_mul,div_mul_eq_mul_div]
  refine add_le_add hs ?_
  rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_div_iff_of_pos_right hd]
  rw [div_pow] at h₂ ⊢
  simp only [div_eq_mul_inv] at h₂ ⊢
  linarith only [he,h₂]

end Critical.Seed
