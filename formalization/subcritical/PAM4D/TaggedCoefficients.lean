import PAM4D.Tagged

open scoped BigOperators

namespace PAM4D

noncomputable section

private def tagDegree (m : Fin 2 →₀ ℕ) : ℕ × ℕ := (m 0, m 1)

private theorem covarianceTag_tagDegree (m : Fin 2 →₀ ℕ) : covarianceTag (tagDegree m) = m := by
  ext i
  fin_cases i <;> simp [covarianceTag, tagDegree]

/-- Project an arbitrary polynomial to the retained coefficients of the
    bivariate tag algebra. -/
def taggedTruncate (M : ℕ) (P : MvPolynomial (Fin 2) ℂ) : MvPolynomial (Fin 2) ℂ :=
  taggedArrayPoly M (fun d => MvPolynomial.coeff (covarianceTag d) P)

theorem coeff_taggedTruncate {M : ℕ} (P : MvPolynomial (Fin 2) ℂ) {d : ℕ × ℕ}
    (hd : d ∈ covarianceDegrees M) :
    MvPolynomial.coeff (covarianceTag d) (taggedTruncate M P) =
      MvPolynomial.coeff (covarianceTag d) P := coeff_taggedArrayPoly _ hd

/-- Discarded coefficients cannot enter a retained product coefficient. -/
theorem coeff_taggedTruncate_mul {M : ℕ} (P Q : MvPolynomial (Fin 2) ℂ) {d : ℕ × ℕ}
    (hd : d ∈ covarianceDegrees M) :
    MvPolynomial.coeff (covarianceTag d) (taggedTruncate M P * taggedTruncate M Q) =
      MvPolynomial.coeff (covarianceTag d) (P * Q) := by
  simp only [MvPolynomial.coeff_mul]
  apply Finset.sum_congr rfl
  intro a ha
  have h := Finset.mem_antidiagonal.mp ha
  have h₀ : a.1 0 + a.2 0 = d.1 := by
    simpa [covarianceTag] using DFunLike.congr_fun h (0 : Fin 2)
  have h₁ : a.1 1 + a.2 1 = d.2 := by
    simpa [covarianceTag] using DFunLike.congr_fun h (1 : Fin 2)
  have hM := mem_covarianceDegrees.mp hd
  have hLeft : tagDegree a.1 ∈ covarianceDegrees M := mem_covarianceDegrees.mpr (by
    change a.1 0 + a.1 1 ≤ M
    omega)
  have hRight : tagDegree a.2 ∈ covarianceDegrees M := mem_covarianceDegrees.mpr (by
    change a.2 0 + a.2 1 ≤ M
    omega)
  have hl := coeff_taggedTruncate P hLeft
  have hr := coeff_taggedTruncate Q hRight
  simp only [covarianceTag_tagDegree] at hl hr
  rw [hl, hr]

theorem taggedCovarianceNorm_truncate (M : ℕ) (P : MvPolynomial (Fin 2) ℂ) :
    taggedCovarianceNorm M (taggedTruncate M P) = taggedCovarianceNorm M P :=
  Finset.sum_congr rfl fun _ hd => congrArg norm (coeff_taggedTruncate P hd)

theorem taggedCovarianceNorm_mul_general (M : ℕ) (P Q : MvPolynomial (Fin 2) ℂ) :
    taggedCovarianceNorm M (P * Q) ≤ taggedCovarianceNorm M P * taggedCovarianceNorm M Q := by
  have h : taggedCovarianceNorm M (taggedTruncate M P * taggedTruncate M Q) =
      taggedCovarianceNorm M (P * Q) :=
    Finset.sum_congr rfl fun _ hd => congrArg norm (coeff_taggedTruncate_mul P Q hd)
  rw [← h, ← taggedCovarianceNorm_truncate M P, ← taggedCovarianceNorm_truncate M Q]
  exact taggedCovarianceNorm_mul M _ _

theorem taggedCovarianceNorm_one (M : ℕ) : taggedCovarianceNorm M 1 = 1 := by
  unfold taggedCovarianceNorm
  rw [Finset.sum_eq_single (0, 0)]
  · simp [covarianceTag]
  · intro j _ hj
    have hne : covarianceTag j ≠ 0 := fun he => hj (covarianceTag_injective (he.trans (by simp [covarianceTag])))
    simp [MvPolynomial.coeff_one, Ne.symm hne]
  · exact fun hn => (hn (mem_covarianceDegrees.mpr (by simp))).elim

theorem taggedCovarianceNorm_pow_le (M N : ℕ) (P : MvPolynomial (Fin 2) ℂ) :
    taggedCovarianceNorm M (P ^ N) ≤ taggedCovarianceNorm M P ^ N := by
  induction N with
  | zero => simp [taggedCovarianceNorm_one]
  | succ N ih =>
    simp only [pow_succ]
    exact (taggedCovarianceNorm_mul_general M _ _).trans
      (mul_le_mul_of_nonneg_right ih (Finset.sum_nonneg fun _ _ => norm_nonneg _))

/-- The actual truncated coefficient of a word is bounded by the Gaussian
    factor once per pair and the bare factor once per deterministic vertex. -/
theorem taggedCovarianceNorm_word_bound (M j d : ℕ) (G Q : MvPolynomial (Fin 2) ℂ)
    {h q : ℝ} (hG : taggedCovarianceNorm M G ^ 2 ≤ h) (hQ : taggedCovarianceNorm M Q ≤ q) :
    taggedCovarianceNorm M (G ^ (2 * j) * Q ^ d) ≤ h ^ j * q ^ d := by
  have hnn (P : MvPolynomial (Fin 2) ℂ) : 0 ≤ taggedCovarianceNorm M P :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  have h₁ := taggedCovarianceNorm_pow_le M (2 * j) G
  have h₂ := taggedCovarianceNorm_pow_le M d Q
  have hPow : taggedCovarianceNorm M G ^ (2 * j) ≤ h ^ j := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg _) hG _
  exact (taggedCovarianceNorm_mul_general M _ _).trans <|
    mul_le_mul (h₁.trans hPow)
      (h₂.trans (pow_le_pow_left₀ (hnn _) hQ _)) (hnn _) (pow_nonneg ((sq_nonneg _).trans hG) _)

end

end PAM4D
