import PaperAlignment.PowerMarkedRange

/-! A single exponential truncated above at a multiple of the log scale. -/
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Room
open Real Filter Board Tangent.FreeSum
set_option maxHeartbeats 1500000

variable {A M N χ κ γ r ξ K : ℝ}
variable {g : ℝ}

def motionGap (κ K A M : ℝ) := κ/64*cutoffGap κ K A M

theorem motion_gap_eq (hk : 0 < κ) :
    motionGap κ K A M = min (κ/64*M) ((K+2)*A) := by
  rw [motionGap,cutoffGap,mul_min_of_nonneg _ _ (by positivity)]
  congr 1
  field_simp
  ring

theorem RangeReady.motion_short (ht : RangeReady κ K χ A N) (hg : 0 ≤ g)
    (h : farCost κ K A M < N) :
    g*(gradientSize N 1)^3 + g*(gradientSize N 1)^3 ≤ g*A^χ*Real.exp (-(motionGap κ K A M)) := by
  have hn : 1 ≤ N := by linarith only [ht.amount]
  have hN := zero_lt_one.trans_le hn
  have hd : gradientSize N 1 ≤ N := (Real.rpow_le_rpow_of_exponent_le hn
    (by norm_num : (1:ℝ)/8/512 ≤ 1)).trans_eq (Real.rpow_one _)
  have h₁ := pow_le_pow_left₀ (show 0 ≤ farCost κ K A M from (Real.exp_pos _).le) h.le 12
  rw [farCost,← Real.exp_nat_mul,show (↑(12:ℕ):ℝ)*(κ/64*cutoffGap κ K A M/12) = κ/64*cutoffGap κ K A M by norm_num;ring] at h₁
  unfold motionGap
  rw [Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _)]
  have h₂ : 0 ≤ gradientSize N 1 := Real.rpow_nonneg hN.le _
  have h₃ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₂ hd 3) hg
  refine (mul_le_mul (add_le_add h₃ h₃) h₁ (Real.exp_pos _).le (by positivity)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht.order hg)
  linarith only [show 0 ≤ g*N^15 by positivity]

theorem RangeReady.motion_long (ht : RangeReady κ K χ A N) (hg : 0 ≤ g) 
     :
    5*(1/(farCost κ K A M)^12)*(g*(gradientSize N 1)^3) ≤ g*A^χ*Real.exp (-(motionGap κ K A M)) := by
  have hn : 1 ≤ N := by linarith only [ht.amount]
  have hN := zero_lt_one.trans_le hn
  unfold motionGap
  have hd : gradientSize N 1 ≤ N := (Real.rpow_le_rpow_of_exponent_le hn
    (by norm_num : (1:ℝ)/8/512 ≤ 1)).trans_eq (Real.rpow_one _)
  have h₂ : 0 ≤ gradientSize N 1 := Real.rpow_nonneg hN.le _
  rw [farCost,← Real.exp_nat_mul,show (↑(12:ℕ):ℝ)*(κ/64*cutoffGap κ K A M/12) =
      κ/64*cutoffGap κ K A M by norm_num;ring,one_div,← Real.exp_neg]
  refine le_trans (le_of_eq (show 5*Real.exp (-(κ/64*cutoffGap κ K A M))*(g*(gradientSize N 1)^3) =
    (g*(5*(gradientSize N 1)^3))*Real.exp (-(κ/64*cutoffGap κ K A M)) by ring)) ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ h₂ hd 3).trans
      (pow_le_pow_right₀ hn (by decide : 3 ≤ 15))) (by norm_num : (0:ℝ) ≤ 5)).trans ht.order)
    hg) (Real.exp_pos _).le

end Critical.Shield.Method.Vary.Gauge.Room