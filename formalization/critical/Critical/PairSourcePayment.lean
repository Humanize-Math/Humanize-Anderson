import Critical.AlarmScaleExponent

/-! Scale bookkeeping for the two uses of the same transport
estimate. No global maximum of the mean is taken. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force.Mean.PairPath
set_option maxHeartbeats 320000

variable {N U H R C B T L D p : ℝ} {j : ℕ}

theorem count_steps (hn : 1 ≤ N) (hl : 0 ≤ L) (hj : (j:ℝ) ≤ L*N) :
    (j:ℝ)*tiny N^1800 ≤ L*tiny N^1018 := by
  have hp := zero_lt_one.trans_le hn
  have ht := tiny_pos hp
  refine (mul_le_mul hj (pow_le_pow_of_le_one ht.le (tiny_small hn)
    (show 512+1018 ≤ 1800 by decide)) (by positivity) (by positivity)).trans_eq ?_
  rw [pow_add,tiny_512 hp,← mul_assoc,mul_assoc L N,mul_inv_cancel₀ hp.ne',mul_one]

theorem rough_two (hn : 1 ≤ N) (hl : 0 ≤ L) (hj : (j:ℝ) ≤ L*N)
    (hc : 0 ≤ C) (hB : 0 ≤ B) (hp : 0 ≤ p) (hu : p ≤ 1) (hi : H ≤ B/N) :
    C * (p*H+j*tiny N^1800+tiny N^760) ≤ C*(B+L+1)/N := by
  have h := zero_lt_one.trans_le hn
  have ht := tiny_pos h
  have h₀ := (mul_le_mul_of_nonneg_left hi hp).trans
    (mul_le_of_le_one_left (by positivity) hu)
  have he {n : ℕ} (hm : 512 ≤ n) : tiny N^n ≤ N⁻¹ :=
    (pow_le_pow_of_le_one ht.le (tiny_small hn) hm).trans_eq (tiny_512 h)
  have h₁ := (count_steps hn hl hj).trans (mul_le_mul_of_nonneg_left (he (by decide)) hl)
  exact (mul_le_mul_of_nonneg_left (add_le_add (add_le_add h₀ h₁) (he (by decide))) hc).trans_eq
    (by simp only [div_eq_mul_inv]; ring)

theorem rough_three (hn : 1 ≤ N) (hl : 0 ≤ L) (hj : (j:ℝ) ≤ L*N)
    (hc : 0 ≤ C) (hp : 0 ≤ p) (hu : p ≤ 1) (hi : H ≤ tiny N^1018) :
    C * (p*H+j*tiny N^1800+tiny N^1018) ≤ C*(L+2)*tiny N^1018 := by
  have ht := tiny_pos (zero_lt_one.trans_le hn)
  have h₀ := (mul_le_mul_of_nonneg_left hi hp).trans
    (mul_le_of_le_one_left (by positivity) hu)
  exact (mul_le_mul_of_nonneg_left (add_le_add (add_le_add h₀ (count_steps hn hl hj))
    (le_refl _)) hc).trans_eq (by ring)

theorem speed_bound (hn : 1 ≤ N) (hu : 0 ≤ U) (hc : 0 ≤ C)
    (hr : 0 ≤ R) (hb : 0 ≤ B) (ht : 0 ≤ T) :
    C*(T*tiny N^1018 + 2*((U+R/N)*(B/N))) ≤
      C*(T+2*R*B+2*B)*(tiny N^1018 + U/N) := by
  have h := zero_lt_one.trans_le hn
  have h₀ := tiny_pos h
  have h₁ : N⁻¹*N⁻¹ ≤ tiny N^1018 := by
    rw [← tiny_512 h,← pow_add]
    exact pow_le_pow_of_le_one h₀.le (tiny_small hn) (by decide)
  have hs : C*(T*tiny N^1018 + 2*((U+R/N)*(B/N))) =
      C*((T*tiny N^1018 + (2*R*B)*(N⁻¹*N⁻¹)) + (2*B)*(U/N)) := by
    simp only [div_eq_mul_inv]
    ring
  rw [hs,mul_assoc C, mul_add (T + 2 * R * B + 2 * B)]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hc
  · rw [add_mul,add_mul T]
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left h₁ (by positivity))).trans
      (le_add_of_nonneg_right (by positivity))
  · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)

theorem cap (hc : 0 ≤ C) (hb : 0 ≤ B) (ht : 0 ≤ T) (hl : 0 ≤ L) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {N p U H : ℝ} {j : ℕ},
      1 ≤ N → 0 ≤ p → 0 ≤ U → H ≤ B/N → (j:ℝ) ≤ L*N →
      C * (p*H+j*tiny N^1800+T*(tiny N^1018+U/N)) ≤ D/N*p + D*tiny N^1017 + D/N*U := by
  let D := C*B + C*(L+T) + C*T
  have hD : 0 ≤ D := by unfold D; positivity
  refine ⟨D,hD,?_⟩
  intro N p U H j hn hp hu hh hj
  have h := zero_lt_one.trans_le hn
  have ht' := tiny_pos h
  have h₀ : C*B ≤ D := (le_add_of_nonneg_right (show 0 ≤ C*(L+T) by positivity)).trans
    (le_add_of_nonneg_right (by positivity))
  have h₁ : C*(L+T) ≤ D := (le_add_of_nonneg_left (show 0 ≤ C*B by positivity)).trans
    (le_add_of_nonneg_right (by positivity))
  have h₂ : C*T ≤ D := le_add_of_nonneg_left (by positivity)
  have he : tiny N^1018 ≤ tiny N^1017 := pow_le_pow_of_le_one ht'.le (tiny_small hn) (by decide)
  refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hh hp)
    (count_steps hn hl hj)) (le_refl _)) hc).trans ?_
  refine le_trans (le_of_eq ?_) (add_le_add (add_le_add (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right h₀ h.le) hp)
      (mul_le_mul h₁ he (by positivity) hD))
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h₂ h.le) hu))
  ring

end Critical.Shield.Alarm.Mass.Force.Mean.PairPath
