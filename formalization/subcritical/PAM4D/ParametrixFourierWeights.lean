import PAM4D.Localization

/-!
# Fourier matrix weights for the finite torus parametrix

Reindex by the difference of the two matrix indices. The two outer
Green's functions give a square-summable slice, and the mollifier weights
sum at the enlarged period `L / ε`.
-/

open scoped BigOperators ENNReal

noncomputable section
namespace PAM4D

/-- Squared Fourier-matrix weight including the mollifier and both Green factors. -/
def parametrixMatrixWeight (L ε : ℝ) (k l : Grid 4) : ℝ≥0∞ :=
  inverseBracketPow 4 (gridPoint (2 * Real.pi / (L / ε)) (k - l)) *
    (inverseBracketPow 2 (gridPoint (2 * Real.pi / L) k) *
      inverseBracketPow 2 (gridPoint (2 * Real.pi / L) l))

private theorem inverseBracketPow_two_mul_le (x y : Coordinates 4) :
    inverseBracketPow 2 x * inverseBracketPow 2 y ≤
      ENNReal.ofReal (1 / 2) * (inverseBracketPow 4 x + inverseBracketPow 4 y) := by
  have hx : 0 ≤ (bracketSq x)⁻¹ := by unfold bracketSq; positivity
  have hy : 0 ≤ (bracketSq y)⁻¹ := by unfold bracketSq; positivity
  unfold inverseBracketPow
  rw [← ENNReal.ofReal_mul (pow_nonneg hx _), ← ENNReal.ofReal_add (pow_nonneg hx _) (pow_nonneg hy _),
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  apply ENNReal.ofReal_le_ofReal
  nlinarith [sq_nonneg ((bracketSq x)⁻¹ ^ 2 - (bracketSq y)⁻¹ ^ 2)]

private theorem parametrixFourierSlice_le (L : ℝ) (d : Grid 4) :
    (∑' l : Grid 4, inverseBracketPow 2 (gridPoint (2 * Real.pi / L) (d + l)) *
      inverseBracketPow 2 (gridPoint (2 * Real.pi / L) l)) ≤
        ∑' l : Grid 4, inverseBracketPow 4 (gridPoint (2 * Real.pi / L) l) := by
  let w (l : Grid 4) := inverseBracketPow 4 (gridPoint (2 * Real.pi / L) l)
  have hShift : (∑' l, w (d + l)) = ∑' l, w l := (Equiv.addLeft d).tsum_eq _
  calc
    _ ≤ ∑' l, ENNReal.ofReal (1 / 2) * (w (d + l) + w l) :=
      ENNReal.tsum_le_tsum fun l ↦ inverseBracketPow_two_mul_le _ _
    _ = _ := by
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_add, hShift, ← two_mul, ← mul_assoc,
        ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      norm_num [w]

/-- The double lattice sum is bounded by `C L⁸ ε⁻⁴` uniformly over the
physical period and mollification scale. -/
theorem parametrixMatrixWeight_sum :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ {L ε : ℝ}, 1 ≤ L → 0 < ε → ε ≤ 1 →
      (∑' kl : Grid 4 × Grid 4, parametrixMatrixWeight L ε kl.1 kl.2) ≤
        C * ENNReal.ofReal (L ^ 8 * ε⁻¹ ^ 4) := by
  obtain ⟨C, hC, hCbound⟩ := normalized_period_inverseBracketPow (n := 4) (d := 4) (by norm_num)
  refine ⟨C ^ 2, ENNReal.pow_lt_top hC, ?_⟩
  intro L ε hL hε hε₁
  have hLE : 1 ≤ L / ε := (le_div_iff₀ hε).2 (by linarith)
  have hBase (T : ℝ) (hT : 1 ≤ T) :
      (∑' k : Grid 4, inverseBracketPow 4 (gridPoint (2 * Real.pi / T) k)) ≤
        C * ENNReal.ofReal (T ^ 4) := by
    have hT₀ : 0 < T := zero_lt_one.trans_le hT
    have hB := hCbound T hT 0
    simp only [sub_zero] at hB
    have hMul := mul_le_mul_left' hB (ENNReal.ofReal (T ^ 4))
    rw [← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hT₀.le _), ← mul_pow,
      mul_inv_cancel₀ hT₀.ne', one_pow, ENNReal.ofReal_one, one_mul, mul_comm _ C] at hMul
    exact hMul
  let toIndices : Grid 4 × Grid 4 ≃ Grid 4 × Grid 4 :=
    { toFun := fun p ↦ (p.1 + p.2, p.2)
      invFun := fun p ↦ (p.1 - p.2, p.2)
      left_inv := fun p ↦ Prod.ext (add_sub_cancel_right _ _) rfl
      right_inv := fun p ↦ Prod.ext (sub_add_cancel _ _) rfl }
  let S (T : ℝ) := ∑' k : Grid 4, inverseBracketPow 4 (gridPoint (2 * Real.pi / T) k)
  calc
    _ = ∑' dl : Grid 4 × Grid 4,
        inverseBracketPow 4 (gridPoint (2 * Real.pi / (L / ε)) dl.1) *
          (inverseBracketPow 2 (gridPoint (2 * Real.pi / L) (dl.1 + dl.2)) *
            inverseBracketPow 2 (gridPoint (2 * Real.pi / L) dl.2)) := by
      rw [← toIndices.tsum_eq (fun kl ↦ parametrixMatrixWeight L ε kl.1 kl.2)]
      simp [toIndices, parametrixMatrixWeight]
    _ ≤ S (L / ε) * S L := by
      rw [ENNReal.tsum_prod (f := fun d l ↦ inverseBracketPow 4 (gridPoint (2 * Real.pi / (L / ε)) d) *
          (inverseBracketPow 2 (gridPoint (2 * Real.pi / L) (d + l)) *
            inverseBracketPow 2 (gridPoint (2 * Real.pi / L) l)))]
      unfold S
      rw [← ENNReal.tsum_mul_right]
      refine ENNReal.tsum_le_tsum fun d ↦ ?_
      rw [ENNReal.tsum_mul_left]
      exact mul_le_mul_left' (parametrixFourierSlice_le L d) _
    _ ≤ (C * ENNReal.ofReal ((L / ε) ^ 4)) * (C * ENNReal.ofReal (L ^ 4)) :=
      mul_le_mul' (hBase _ hLE) (hBase _ hL)
    _ = _ := by
      rw [mul_mul_mul_comm, ← pow_two, ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      rw [div_eq_mul_inv, mul_pow]
      ring

end PAM4D
