import FixedMass.ThirdDefectClockEnvelope

/-! The real envelope for the ENNReal-weighted physical hierarchy
forcing in the third-defect prefix estimate. -/

open scoped ENNReal

noncomputable section
namespace FixedMass

set_option maxHeartbeats 650000 in
theorem physicalThirdDefectSourceEnvelope_le {s Z b db τ : ℝ} (q : ℕ → ℝ≥0∞)
    {Q₁ Q₂ Q₃ Q₄ Z₀ Z₁ B D T₀ : ℝ} (hs : 0 ≤ s)
    (hQ₁ : 0 ≤ Q₁) (hQ₂ : 0 ≤ Q₂) (hQ₃ : 0 ≤ Q₃) (hQ₄ : 0 ≤ Q₄)
    (h1 : q 1 ≤ ENNReal.ofReal Q₁) (h2 : q 2 ≤ ENNReal.ofReal (Q₂+Z))
    (h3 : q 3 ≤ ENNReal.ofReal Q₃) (h4 : q 4 ≤ ENNReal.ofReal Q₄)
    (hZ : 0 ≤ Z ∧ Z ≤ Z₀+Z₁*Real.exp (-2*s)) (hZ₀ : 0 ≤ Z₀) (hZ₁ : 0 ≤ Z₁)
    (hB : 0 ≤ b ∧ b ≤ B) (hD : 0 ≤ db ∧ db ≤ D) (hτ : 0 ≤ τ ∧ τ ≤ T₀) :
    let M := 2*Q₂+3*(Z₀+Z₁)
    q 4+q 1*q 3+ENNReal.ofReal Z*(2*q 2+ENNReal.ofReal Z)+ENNReal.ofReal (τ*b^2+2*b*db) ≤
      ENNReal.ofReal (Q₄+Q₁*Q₃+Z₀*M+T₀*B^2+2*B*D+(Z₁*M)*Real.exp (-2*s)) := by
  intro M
  have hC : 0 ≤ τ*b^2+2*b*db := add_nonneg (mul_nonneg hτ.1 (sq_nonneg _))
    (mul_nonneg (mul_nonneg (by norm_num) hB.1) hD.1)
  have hP : 0 ≤ 2*(Q₂+Z)+Z := add_nonneg (mul_nonneg (by norm_num) (add_nonneg hQ₂ hZ.1)) hZ.1
  have hR : q 4+q 1*q 3+ENNReal.ofReal Z*(2*q 2+ENNReal.ofReal Z)+ENNReal.ofReal (τ*b^2+2*b*db) ≤
      ENNReal.ofReal Q₄+ENNReal.ofReal Q₁*ENNReal.ofReal Q₃+
        ENNReal.ofReal Z*(2*ENNReal.ofReal (Q₂+Z)+ENNReal.ofReal Z)+ENNReal.ofReal (τ*b^2+2*b*db) :=
    add_le_add_right (add_le_add (add_le_add h4 (mul_le_mul' h1 h3))
      (mul_le_mul_left' (add_le_add_right (mul_le_mul_left' h2 2) _) _)) _
  have hS : ENNReal.ofReal Q₄+ENNReal.ofReal Q₁*ENNReal.ofReal Q₃+
      ENNReal.ofReal Z*(2*ENNReal.ofReal (Q₂+Z)+ENNReal.ofReal Z)+ENNReal.ofReal (τ*b^2+2*b*db) =
      ENNReal.ofReal (Q₄+Q₁*Q₃+Z*(2*(Q₂+Z)+Z)+(τ*b^2+2*b*db)) := by
    rw [← ENNReal.ofReal_mul hQ₁,← ENNReal.ofReal_add hQ₄ (mul_nonneg hQ₁ hQ₃),
      show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
      ← ENNReal.ofReal_add (mul_nonneg (by norm_num) (add_nonneg hQ₂ hZ.1)) hZ.1,
      ← ENNReal.ofReal_mul hZ.1,
      ← ENNReal.ofReal_add (add_nonneg hQ₄ (mul_nonneg hQ₁ hQ₃)) (mul_nonneg hZ.1 hP),
      ← ENNReal.ofReal_add (add_nonneg (add_nonneg hQ₄ (mul_nonneg hQ₁ hQ₃)) (mul_nonneg hZ.1 hP)) hC]
  exact (hR.trans_eq hS).trans (ENNReal.ofReal_le_ofReal (thirdDefect_sourceEnvelope_le hs
    ⟨hQ₁,le_rfl⟩ ⟨add_nonneg hQ₂ hZ.1,le_rfl⟩ ⟨hQ₃,le_rfl⟩ le_rfl hZ hZ₀ hZ₁ hB hD hτ hQ₂))

end FixedMass
