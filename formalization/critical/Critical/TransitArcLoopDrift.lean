import Critical.TransitArcSourceRate

noncomputable section
namespace Critical.Tangent.Cubic.Feed
open Origin
set_option maxHeartbeats 320000

variable {N σ H r t δ : ℝ}

theorem Wide.small_drift (h : Wide N) : 1/Origin.root N^2 ≤ 1/100 := by
  have hh : 10 ≤ Origin.root N := by linarith only [h.2.1]
  exact one_div_le_one_div_of_le (by norm_num)
    ((show (100:ℝ) = 10^2 by norm_num).le.trans (pow_le_pow_left₀ (by norm_num) hh _))

theorem drift_total (hn : 0 < N) (hs : 0 ≤ σ) (hr : -3*N ≤ r) (ht : t ≤ 0) :
    driftBound N σ r t - driftBound N σ r r ≤ 4*driftScale N σ := by
  rw [driftBound,driftBound,← mul_sub,mul_comm (4:ℝ),sub_self,Real.exp_zero]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hs (sq_nonneg _))
  linarith only [div_nonpos_of_nonpos_of_nonneg ht hn.le,
    (le_div_iff₀ hn).mpr hr,Real.exp_pos (r-t)]

theorem drift_combine (hn : Wide N) (hs : 0 ≤ σ) (hh : 0 ≤ H)
    (hr : -3*N ≤ r) (ht : t ≤ 0) :
    3*(driftBound N (σ+H) r t - driftBound N (σ+H) r r) +
      (3*driftScale N σ + 3*driftScale N H) + 6*(1/Origin.root N^2)*H ≤
        21*(1/Origin.root N^2)*(σ+H) := by
  have he := drift_total (zero_lt_one.trans_le hn.1) (add_nonneg hs hh) hr ht
  unfold driftScale at he ⊢
  have hx := div_nonneg hs (sq_nonneg (Origin.root N))
  simp only [div_eq_mul_inv] at he hx ⊢
  linarith only [he,hx]

theorem drift_limit (hn : Wide N) (hs : 0 ≤ σ) (hd : δ < 1/200) :
    21*(1/Origin.root N^2)*(σ+4*σ) ≤ N^(-(2*δ))*σ/64 := by
  have hp := zero_lt_one.trans_le hn.1
  have hk : 0 < Origin.root N := by linarith only [hn.2.1]
  have h₀ : (Origin.root N)⁻¹ ≤ N^(-(2*δ)) := by
    rw [Origin.root,← Real.rpow_neg hp.le]
    exact Real.rpow_le_rpow_of_exponent_le hn.1 (by linarith only [hd])
  refine le_trans ?_ (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h₀ hs)
    (by norm_num : (0:ℝ) ≤ 64))
  field_simp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have he := mul_le_mul_of_nonneg_right hn.2.1 (mul_nonneg hs hk.le)
  linarith only [he,mul_nonneg hs hk.le]

end Critical.Tangent.Cubic.Feed
