import Critical.TransitArcGainPeak

noncomputable section
namespace Critical.Tangent.Cubic.Feed
open Set
set_option maxHeartbeats 270000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {tick : ℕ → ℝ} {Y F : ℕ → ℝ → E} {i j : ℕ} {r y A : ℝ} {M G : ℕ → ℝ → ℝ}

theorem negative_exp {x : ℝ} (h : |x| ≤ 1) : Real.exp (-x) ≤ 3 :=
  (Real.exp_le_exp.mpr ((neg_le_abs x).trans h)).trans
    (by
      have hh := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(1/6)))
        (Real.exp_pos (1/6)).le
      rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at hh
      have he : Real.exp (1/6) ≤ 6/5 := by linarith only [hh]
      have ht := pow_le_pow_left₀ (Real.exp_pos _).le he 6
      rw [← Real.exp_nat_mul,show (↑(6:ℕ):ℝ)*(1/6) = 1 by norm_num] at ht
      exact ht.trans (by norm_num))

private theorem exp_diff {x : ℝ} (h : |x| ≤ 1) (z : ℝ) :
    Real.exp (-x) - Real.exp (-z) ≤ 3 * |x-z| := by
  have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (x-z)) (Real.exp_pos (-x)).le
  rw [← Real.exp_add,show -x+(x-z) = -z by ring] at he
  have hr := mul_le_mul (negative_exp h) (le_refl |x-z|) (abs_nonneg _) (by norm_num)
  linarith only [he,hr,mul_le_mul_of_nonneg_left (neg_le_abs (x-z)) (Real.exp_pos (-x)).le]

theorem exp_diff_abs {x z : ℝ} (hx : |x| ≤ 1) (hz : |z| ≤ 1) :
    |Real.exp (-x) - Real.exp (-z)| ≤ 3 * |x-z| := by
  have he := exp_diff hz x
  rw [abs_sub_comm z x] at he
  exact abs_le.mpr ⟨by linarith only [he],exp_diff hx z⟩

def rescaled (M : ℕ → ℝ → ℝ) (Y : ℕ → ℝ → E) (n : ℕ) (u : ℝ) :=
  Real.exp (-M n u) • Y n u

theorem rescaled_deriv {n : ℕ} {t : ℝ}
    (h : HasDerivAt (Y n) (F n t) t) (hm : HasDerivAt (M n) (G n t) t) :
    HasDerivAt (rescaled M Y n) (Real.exp (-M n t) • (F n t - G n t • Y n t)) t := by
  convert hm.neg.exp.smul h using 1
  simp only [smul_sub,smul_add,smul_neg,smul_smul,mul_neg,neg_smul,sub_eq_add_neg,add_comm]

theorem rescaled_error {n : ℕ} {t : ℝ} (hm : |M n t| ≤ 1) :
    ‖rescaled M Y n t - Y n t‖ ≤ 3 * |M n t| * ‖Y n t‖ := by
  have he := exp_diff_abs hm (by norm_num : |(0:ℝ)| ≤ 1)
  simp only [neg_zero,Real.exp_zero,sub_zero] at he
  rw [rescaled,show Real.exp (-M n t) • Y n t - Y n t =
    (Real.exp (-M n t)-1) • Y n t by rw [sub_smul,one_smul],norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right he (norm_nonneg _)

theorem rescaled_jump {x z : ℝ} {a b T : E} (hx : |x| ≤ 1) (hz : |z| ≤ 1)
    (hb : ‖b‖ ≤ ‖T‖) :
    ‖Real.exp (-x) • a - Real.exp (-z) • b‖ ≤ 3*‖a-b‖ + 3*‖x • T - z • T‖ := by
  rw [show Real.exp (-x) • a - Real.exp (-z) • b =
    Real.exp (-x) • (a-b) + (Real.exp (-x)-Real.exp (-z)) • b by
      rw [smul_sub,sub_smul,sub_add_sub_cancel]]
  refine (norm_add_le _ _).trans ?_
  rw [← sub_smul,norm_smul,norm_smul,norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_eq_abs,Real.norm_eq_abs,← mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_right (negative_exp hx) (norm_nonneg _))
    (mul_le_mul (exp_diff_abs hx hz) hb (norm_nonneg _) (by positivity))

end Critical.Tangent.Cubic.Feed
