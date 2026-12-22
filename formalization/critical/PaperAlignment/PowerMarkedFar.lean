import PaperAlignment.PowerMarkedRange

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Room
open Real Filter
set_option maxHeartbeats 1500000

variable {A M N χ κ γ r ξ K : ℝ} {D α : ℝ}

def cropWidth (κ K A M r : ℝ) := cutoffGap κ K A M / 8 * r

structure FarTests (κ K A M r D α γ ξ N : ℝ) : Prop where
  positive : 0 ≤ cropWidth κ K A M r
  size : D*r ≤ cropWidth κ K A M r
  shrink : M*r/8 + 3*cropWidth κ K A M r ≤ M*r
  decay : Real.exp (-(κ/8)*(cropWidth κ K A M r/r)) ≤ 1/(farCost κ K A M)^12
  level : 1/(farCost κ K A M)^12 ≤ 1/N^12
  probes : N ≤ Real.exp (6*(κ/8)*(cropWidth κ K A M r/r))
  ceiling : Real.exp (6*(κ/8)*(cropWidth κ K A M r/r)) ≤ Real.exp ((ξ-21)*A)
  select : Real.exp (6*(κ/8)*(cropWidth κ K A M r/r))^8 ≤ Real.exp (α*(cropWidth κ K A M r/r))
  test : ∀ {d : ℝ}, 0 ≤ d → Real.exp (γ*M)^4*d ≤ N → d ≤ 1/(farCost κ K A M)^220

theorem RangeReady.tests (ht : RangeReady κ K χ A N)
    (hk : 0 < κ) (hu : κ ≤ 1) (hg : κ ≤ γ) (ha : 6*κ ≤ α)
    (hξ : 6*(K+2) ≤ ξ-21) (hd : Real.exp (8*D) ≤ N)
    (hr : 0 < r) (hm : 0 ≤ M) (hN : N ≤ farCost κ K A M) :
    FarTests κ K A M r D α γ ξ N := by
  let L := cutoffGap κ K A M
  have hn : 0 < N := by linarith only [ht.amount]
  have hA := hn.trans_le ht.small
  have hU := hn.trans_le hN
  have he : 8*D ≤ κ/64*L/12 := Real.exp_le_exp.mp (hd.trans hN)
  have he' : Real.log N ≤ κ/64*L/12 := (Real.log_le_iff_le_exp hn).mpr hN
  have h₀ : 0 ≤ L := by
    have hh := Real.log_nonneg (show 1 ≤ N by linarith only [ht.amount])
    by_contra! h
    linarith only [hh,he',mul_neg_of_pos_of_neg hk h]
  have h₁ : L ≤ M := min_le_left _ _
  have h₂ : κ*L ≤ L := mul_le_of_le_one_left h₀ hu
  have h₃ : L ≤ 64*(K+2)*A/κ := min_le_right _ _
  have h₄ : cropWidth κ K A M r/r = L/8 := mul_div_cancel_right₀ _ hr.ne'
  constructor
  · exact mul_nonneg (by positivity : 0 ≤ L/8) hr.le
  · exact mul_le_mul_of_nonneg_right (by linarith only [he,h₂,h₀] : D ≤ L/8) hr.le
  · change M*r/8 + 3*(L/8*r) ≤ _
    linarith only [mul_le_mul_of_nonneg_right h₁ hr.le,mul_nonneg hm hr.le]
  · rw [h₄,farCost,← Real.exp_nat_mul,one_div,← Real.exp_neg,Real.exp_le_exp]
    change -(κ/8)*(L/8) ≤ -((↑(12:ℕ):ℝ)*(κ/64*L/12))
    norm_num
    exact le_of_eq (by ring)
  · exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hn.le hN _)
  · rw [h₄,← Real.log_le_iff_le_exp hn]
    linarith only [he',mul_nonneg hk.le h₀]
  · rw [h₄,Real.exp_le_exp]
    linarith only [(le_div_iff₀ hk).mp h₃,mul_le_mul_of_nonneg_right hξ hA.le]
  · rw [h₄,← Real.exp_nat_mul,Real.exp_le_exp]
    norm_num
    linarith only [mul_le_mul_of_nonneg_right ha h₀]
  · intro d hd' hd''
    have hp : farCost κ K A M * farCost κ K A M^220 ≤ Real.exp (γ*M)^4 := by
      rw [← pow_succ',farCost,← Real.exp_nat_mul,← Real.exp_nat_mul,Real.exp_le_exp]
      change (↑(220+1:ℕ):ℝ)*(κ/64*L/12) ≤ (↑(4:ℕ):ℝ)*(γ*M)
      norm_num
      linarith only [mul_le_mul_of_nonneg_left h₁ hk.le,mul_le_mul_of_nonneg_right hg hm,
        mul_nonneg hk.le h₀]
    apply le_of_mul_le_mul_left _ hU
    rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity : 0 < (farCost κ K A M)^220)]
    rw [mul_right_comm]
    exact (mul_le_mul_of_nonneg_right hp hd').trans (hd''.trans hN)

end Critical.Shield.Method.Vary.Gauge.Room

