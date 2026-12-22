import Critical.TransitArcLoopBudget

noncomputable section
namespace Critical.Tangent.Cubic.Feed
open Origin
set_option maxHeartbeats 450000
set_option maxRecDepth 3500
variable {H N M σ t r u K : ℝ}

def plainCost (N r t : ℝ) := 1/Origin.root N^48 * (1/N + Real.exp (r-t))

private theorem plain_short (hh : 2 ≤ H) (t r : ℝ) :
    H/H^100 * (Real.exp ((r-t)/2) + 1/H^100) ≤
      1/H^48 * (1/H^100 + Real.exp (r-t)) := by
  have hp : 0 < H := by linarith only [hh]
  have hl : 1 ≤ H := by linarith only [hh]
  have hu : H^50 * (1/H^100) ≤ 1 := by
    rw [← mul_div_assoc,mul_one,div_le_one (by positivity)]
    exact pow_le_pow_right₀ hl (by decide)
  have he : Real.exp ((r-t)/2)^2 = Real.exp (r-t) := by
    rw [← Real.exp_nat_mul]; push_cast; ring_nf
  have hv := sq_nonneg (H^50 * Real.exp ((r-t)/2) - 1)
  rw [sub_sq,mul_pow,he,← pow_mul] at hv
  have hw : H^50 * (Real.exp ((r-t)/2) + 1/H^100) ≤ 2*(1+H^100*Real.exp (r-t)) := by
    rw [mul_add]
    linarith only [hu,hv,show 0 ≤ H^100*Real.exp (r-t) by positivity]
  have hy := hw.trans (mul_le_mul_of_nonneg_right hh (by positivity))
  apply le_of_mul_le_mul_left _ (show 0 < H^149 by positivity)
  refine le_trans (b:=H^50 * (Real.exp ((r-t)/2) + 1/H^100)) (le_of_eq ?_) (hy.trans_eq ?_)
  · field_simp
    ring
  field_simp
  ring

theorem plain_price (h : Wide N) (hm : N ≤ M) (hu : u ≤ r) (_hk : 0 ≤ K) (hK : K ≤ Origin.root N) :
    K/M * (Real.exp (-(t-u)/2) + M⁻¹) ≤ plainCost N r t := by
  have hp := zero_lt_one.trans_le h.1
  have hq := hp.trans_le hm
  have hh : 2 ≤ Origin.root N := by linarith only [h.2.1]
  have he := plain_short hh t r
  rw [hundred hp] at he
  refine le_trans ?_ he
  rw [← one_div M]
  gcongr
  linarith only [hu]

theorem plain_fee (h : Wide N) (hs : 0 ≤ σ) (r t : ℝ) :
    (2*(2*(allowanceScale N * duoScale N σ) + 2*(allowanceScale N * duoScale N σ))) *
      plainCost N r t ≤ pairSize N (packet N σ) r t/16 := by
  let R := Origin.root N
  have hh : 1 ≤ R := by unfold R; linarith only [h.2.1]
  have hp := zero_lt_one.trans_le hh
  have hn := zero_lt_one.trans_le h.1
  have hd : allowanceScale N ≤ R :=
    Real.rpow_le_rpow_of_exponent_le h.1 (by norm_num)
  rw [plainCost,pairSize,← mul_assoc, mul_div_right_comm]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  change 2*(2*(allowanceScale N * (R^10*σ)) + 2*(allowanceScale N * (R^10*σ))) * (1/R^48) ≤
    R^4*σ/R^8/16
  have hk : 128 ≤ R^33 :=
    (show 128 ≤ R by unfold R; linarith only [h.2.1]).trans (le_self_pow₀ hh (by decide))
  refine le_trans (b:=2*(2*(R * (R^10*σ)) + 2*(R * (R^10*σ))) * (1/R^48)) (by gcongr) ?_
  have he := mul_le_mul_of_nonneg_right hk hs
  rw [← mul_div_assoc, mul_one,div_div,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right he (show 0 ≤ R^19 by positivity)]

end Critical.Tangent.Cubic.Feed
