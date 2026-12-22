import Critical.TransitArcSourceRate

noncomputable section
namespace Critical.Tangent.Origin
open Filter Topology
set_option maxHeartbeats 260000
variable {N r t σ δ : ℝ}

theorem adjusted_price (hn : 1 ≤ N) (hx : 512 ≤ root N) (hs : 0 ≤ σ) (hd : δ < 1/200)
    (hr : -3*N ≤ r) (ht : t ≤ 0) :
    driftBound N σ r t - driftBound N σ r r + 4*driftScale N σ ≤ N^(-(2*δ))*σ/64 := by
  have hp := zero_lt_one.trans_le hn
  have hk : 0 < root N := by linarith only [hx]
  have h₀ : (root N)⁻¹ ≤ N^(-(2*δ)) := by
    rw [root,← Real.rpow_neg hp.le]
    exact Real.rpow_le_rpow_of_exponent_le hn (by linarith only [hd])
  have h₁ : 0 ≤ driftScale N σ := div_nonneg hs (sq_nonneg _)
  have he : t/N - Real.exp (r-t) - (r/N - Real.exp (r-r)) + 4 ≤ 8 := by
    rw [sub_self,Real.exp_zero]
    linarith only [div_nonpos_of_nonpos_of_nonneg ht hp.le,
      (le_div_iff₀ hp).mpr hr,Real.exp_pos (r-t)]
  refine le_trans (b:=driftScale N σ * 8) ?_ ?_
  · unfold driftBound
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left he h₁)
  refine le_trans ?_ (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h₀ hs)
    (by norm_num : (0:ℝ) ≤ 64))
  unfold driftScale
  rw [div_mul_eq_mul_div,div_le_iff₀ (pow_pos hk 2)]
  rw [show (root N)⁻¹ * σ/64 * root N^2 = root N*σ/64 by field_simp; ring]
  linarith only [mul_le_mul_of_nonneg_right hx hs]

end Critical.Tangent.Origin
