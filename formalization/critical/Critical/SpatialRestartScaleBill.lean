import Critical.SpatialRestartCost

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Board
open Filter
set_option maxHeartbeats 260000

/-- Window price after the volume factor cancels the last four
inverse powers of the old length. -/
theorem pulse_volume {t b L A κ x : ℝ} (ht : t = x^2) :
    pulsePrice t b L A κ * (2*(A^2*(A^2*x)))^4 =
      (t/b)^5*(16*(Real.exp κ*L)^2)*A^18 := by
  rw [ht]
  unfold pulsePrice
  simp only [div_pow,div_eq_mul_inv]
  ring

theorem pulse_power {t b L A κ x : ℝ} {n : ℕ} (ht : t = x^2)
    (ht₀ : 0 ≤ t) (hb : 0 < b) (ha : 7 ≤ A)
    (hc : 16*(Real.exp κ*L)^2 ≤ A) (hr : t/b ≤ A^n) :
    pulsePrice t b L A κ * (2*A^25+5)^4 * (2*(A^2*(A^2*x)))^4 ≤ A^(n*5+123) := by
  have ha₁ : 1 ≤ A := by linarith
  have ha₀ : 0 ≤ A := zero_le_one.trans ha₁
  have hs : 2*A^25+5 ≤ A^26 := by
    have hu := one_le_pow₀ (n:=25) ha₁
    rw [show (26:ℕ) = 25+1 by rfl,pow_succ A 25]
    linarith only [mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ A^25),hu]
  rw [mul_right_comm,pulse_volume ht]
  refine (mul_le_mul (mul_le_mul_of_nonneg_right
    (mul_le_mul (pow_le_pow_left₀ (div_nonneg ht₀ hb.le) hr 5) hc (by positivity)
      (by positivity)) (by positivity)) (pow_le_pow_left₀ (by positivity) hs 4)
      (by positivity) (by positivity)).trans_eq ?_
  rw [←pow_mul,←pow_mul,pow_add A (n*5)]
  ring

theorem pulse_rough {t b L A κ : ℝ} (ht : t ≤ 1) (ht₀ : 0 ≤ t)
    (hb : Real.exp (-(2*A)) ≤ b) (hc : (Real.exp κ*(L*A))^2 ≤ Real.exp A)
    (hL : 3*(L*A)^2 ≤ Real.exp A) (γ : ℝ) :
    pulsePrice t b L A κ ≤ Real.exp (11*A) ∧
    pulseLoss t b L A γ ≤ Real.exp (7*A)*Real.exp (-(γ*A^2)) := by
  have hb₀ : 0 < b := (Real.exp_pos _).trans_le hb
  have hu : t^3 ≤ 1 := pow_le_one₀ ht₀ ht
  have hh (n : ℕ) : t^3/b^n ≤ Real.exp ((n:ℝ)*(2*A)) := by
    refine (div_le_div₀ zero_le_one hu (by positivity) (pow_le_pow_left₀ (by positivity) hb n)).trans_eq ?_
    rw [one_div,←Real.exp_nat_mul,←Real.exp_neg]
    ring_nf
  constructor
  · refine (mul_le_mul (hh 5) hc (sq_nonneg _) (Real.exp_pos _).le).trans_eq ?_
    rw [←Real.exp_add]
    norm_num
    ring
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  refine (mul_le_mul (hh 3) hL (by positivity) (Real.exp_pos _).le).trans_eq ?_
  rw [←Real.exp_add]
  norm_num
  ring

end Critical.Shield.Method.Vary.Gauge.Board
