import PaperAlignment.WaveAverageNorm

/-! Clipping the mean of squares costs only first absolute errors before squaring. -/
noncomputable section
namespace Critical.Waves

variable {n : ℕ}

theorem upper_clip {x : ℝ} (hx : 0 ≤ x) : min 1 (x^2) = (min 1 x)^2 := by
  rcases le_total x 1 with h|h
  · rw [min_eq_right h,min_eq_right (pow_le_one₀ hx h)]
  · rw [min_eq_left h,min_eq_left (one_le_pow₀ h),one_pow]

theorem upper_lip {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |min 1 (x^2) - min 1 (y^2)| ≤ 2 * |x-y| := by
  rw [upper_clip hx,upper_clip hy, sq_sub_sq,abs_mul]
  have h : |min 1 x - min 1 y| ≤ |x-y| :=
    (abs_min_sub_min_le_max 1 x 1 y).trans
      (max_le (by simp) le_rfl)
  have he : |min 1 x + min 1 y| ≤ 2 := by
    rw [abs_of_nonneg (add_nonneg (le_min zero_le_one hx) (le_min zero_le_one hy))]
    linarith only [min_le_left (1:ℝ) x,min_le_left (1:ℝ) y]
  exact mul_le_mul he h (abs_nonneg _) (by norm_num)

theorem estimate_change (u v : WaveIndex n → ℝ) :
    |estimate u - estimate v| ≤ 2 * (waveNorm (u-v) / (n:ℝ)^2) := by
  unfold estimate
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
  · rw [sub_self,abs_zero]
    exact mul_nonneg (by norm_num) (div_nonneg (waveNorm_nonneg _) (sq_nonneg _))
  rw [← norm_normalize,← norm_normalize v]
  refine (upper_lip (div_nonneg (waveNorm_nonneg _) (sq_nonneg _))
    (div_nonneg (waveNorm_nonneg _) (sq_nonneg _))).trans ?_
  rw [← sub_div,abs_div,abs_of_nonneg (sq_nonneg (n:ℝ))]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (waveNorm_sub u v)
    (sq_nonneg _)) (by norm_num)

theorem estimate_sum (u v : WaveIndex n → ℝ) :
    |estimate u - estimate v| ≤ 2 * ((∑ k, |u k - v k|) / (n:ℝ)^2) :=
  (estimate_change u v).trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (waveNorm_sum _) (sq_nonneg _)) (by norm_num))

theorem estimate_range (hn : 0 < n) (v : WaveIndex n → ℝ) :
    1/(n:ℝ)^2 ≤ estimate v ∧ estimate v ≤ 1 := by
  have hh : (1:ℝ) ≤ n := by exact_mod_cast hn
  exact ⟨le_max_left _ _,max_le (one_div_le_one_div_of_le zero_lt_one
    (one_le_pow₀ hh) |>.trans_eq (one_div_one)) (min_le_left _ _)⟩

theorem estimate_better {b : ℝ} (hl : 1/(n:ℝ)^2 ≤ b) (hu : b ≤ 1)
    (v : WaveIndex n → ℝ) : |estimate v - b| ≤ |squareMean v - b| := by
  have he : max (1/(n:ℝ)^2) (min 1 b) = b := by rw [min_eq_right hu,max_eq_right hl]
  calc
    _ = |estimate v - max (1/(n:ℝ)^2) (min 1 b)| := by rw [he]
    _ ≤ _ := (abs_max_sub_max_le_max _ _ _ _).trans
      (max_le (by simp)
        ((abs_min_sub_min_le_max _ _ _ _).trans
        (max_le (by simp) le_rfl)))

end Critical.Waves
end
