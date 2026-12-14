import FixedMass.OrdinaryCovarianceSource

/-! A real-valued forcing bound for the projected covariance source,
with the third cumulant and the mean--covariance products explicit. -/

open Filter Function MeasureTheory PAM4D
open scoped ENNReal FixedMass Classical

noncomputable section
namespace FixedMass

theorem ordinaryCovarianceHierarchySource_le_ofReal (Q : ℕ → ℝ≥0∞)
    {A B D : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (h₁ : Q 1 ≤ ENNReal.ofReal A) (h₂ : Q 2 ≤ ENNReal.ofReal B) (h₃ : Q 3 ≤ ENNReal.ofReal D) :
    (∑ i : Fin 2, ordinaryHierarchySlotSource i Q) ≤ ENNReal.ofReal (2*D+4*(A*B)) := by
  refine (ordinaryCovarianceHierarchySource_le Q h₁ h₂ h₃).trans_eq ?_
  rw [ENNReal.ofReal_add (mul_nonneg (by norm_num) hD) (mul_nonneg (by norm_num) (mul_nonneg hA hB)),
    ENNReal.ofReal_mul (show 0 ≤ (2 : ℝ) by norm_num),
    ENNReal.ofReal_mul (show 0 ≤ (4 : ℝ) by norm_num),ENNReal.ofReal_mul hA]
  norm_num

end FixedMass

