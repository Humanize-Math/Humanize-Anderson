import Critical.AnnulusFreeRecoveryScale

noncomputable section
namespace Critical.Tangent.FreeSum
set_option maxHeartbeats 440000
variable {N H : ℝ}

theorem half_fee (hn : 64 ≤ N) (hh : 0 ≤ H) {e : ℝ} (he : 0 ≤ e)
    (hu : e ≤ N) :
    153*H/N^5 ≤ (N^(1/5000:ℝ)*N^(-1/8:ℝ)*H/8/2)/(2+4*e)/2 := by
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2),div_mul_eq_mul_div, mul_right_comm (153:ℝ) H 2,show (153:ℝ)*2 = 306 by norm_num]
  have hn' : 1 ≤ N := by linarith
  have hp := zero_lt_one.trans_le hn'
  have h₀ : N⁻¹ ≤ N^(-1/8:ℝ) := by
    rw [←Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hn' (by norm_num)
  have h₁ := h₀.trans (le_mul_of_one_le_left (by positivity)
    (Real.one_le_rpow hn' (show (0:ℝ) ≤ 1/5000 by norm_num)))
  have h₂ : (29376:ℝ) ≤ N^3 := by
    exact le_trans (by norm_num : (29376:ℝ) ≤ 64^3) (pow_le_pow_left₀ (by norm_num) hn _)
  have h₃ : 2+4*e ≤ 6*N := by linarith
  calc
    _ ≤ 306*H/N^5 * (2+4*e) / (2+4*e) := by rw [mul_div_cancel_right₀ _ (by positivity)]
    _ ≤ 306*H/N^5 * (6*N) / (2+4*e) := by gcongr
    _ ≤ N⁻¹*H/8/2 / (2+4*e) := by
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      calc
        _ = 29376 * H / (N^4 * 16) := by field_simp; ring
        _ ≤ N^3 * H / (N^4 * 16) := by gcongr
        _ = _ := by field_simp; ring
    _ ≤ _ := by gcongr

end Critical.Tangent.FreeSum
