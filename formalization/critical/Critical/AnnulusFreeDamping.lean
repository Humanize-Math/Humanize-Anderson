import Critical.AnnulusFreeExponential

noncomputable section
namespace Critical.Tangent.FreeSum
open Real
set_option maxHeartbeats 420000

variable {κ d M N B C g t : ℝ}

theorem close_exponent (hκ : 0 < κ) (hm : 1 ≤ M) (hq : 24 ≤ κ*M)
    (hn : 1 ≤ N) (hd : d ≤ 256*(1+|M|)*log N/8) :
    12*log N+κ/128*d ≤ κ*(M*log N) := by
  have ht := log_nonneg hn
  rw [abs_of_pos (zero_lt_one.trans_le hm)] at hd
  have h₀ : d ≤ 64*(M*log N) := by
    linarith only [hd,mul_le_mul_of_nonneg_right hm ht]
  linarith only [mul_le_mul_of_nonneg_right hq ht,mul_le_mul_of_nonneg_left h₀ hκ.le]

theorem far_exponent (hκ : 0 < κ) (hm : 1 ≤ M) (hq : 24 ≤ κ*M)
    (hn : 1 ≤ N) (hd : 256*(1+|M|)*log N/8 ≤ d) :
    12*log N+κ/128*d ≤ κ*d := by
  have ht := log_nonneg hn
  rw [abs_of_pos (zero_lt_one.trans_le hm)] at hd
  have h₀ : M*log N ≤ d := by
    linarith only [hd,mul_le_mul_of_nonneg_right hm ht,ht]
  linarith only [mul_le_mul_of_nonneg_right hq ht,mul_le_mul_of_nonneg_left h₀ hκ.le,ht]

theorem gradient_charge (hκ : 0 < κ) (_hB : 0 ≤ B)
    (hn : 1 ≤ N) (hu : decayVolume hκ * B ≤ N/16)
    (hg : 0 < g) (ht : 0 ≤ t) (hd : 12*log N+κ/128*d ≤ κ*C) :
    decayVolume hκ * (g*B*exp (-κ*C)*t) ≤
      (g/N^11 * exp (-(κ/128)*d))/2*t := by
  have hp := zero_lt_one.trans_le hn
  have he : exp (-κ*C) ≤ exp (-(κ/128)*d) / N^12 := by
    rw [le_div_iff₀ (by positivity),show N^12 = exp (12*log N) by
      rw [show (12:ℝ) = (↑(12:ℕ) : ℝ) by norm_num,exp_nat_mul,exp_log hp],←exp_add,exp_le_exp]
    linarith only [hd]
  rw [←mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ ht
  calc
    _ = g * (decayVolume hκ * B * exp (-κ*C)) := by ring
    _ ≤ g * (N/16 * (exp (-(κ/128)*d) / N^12)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hu he (exp_pos _).le (by positivity)) hg.le
    _ = (g/N^11 * exp (-(κ/128)*d))/16 := by
      field_simp
      ring
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by norm_num) (by norm_num)

end Critical.Tangent.FreeSum
