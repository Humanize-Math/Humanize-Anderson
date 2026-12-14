import FixedMass.PhysicalMarkedResponseErrorRate

/-! Scalar orders in the marked response comparison. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass ENNReal Classical

noncomputable section
namespace FixedMass

theorem markedRG_clockForcing_coefficients {m A Γ g R C₀ C₁ Cj J L : ℝ}
    (hm : 0 ≤ m) (hA : 1 ≤ A) (hΓ : 1 ≤ Γ) (hg : 0 ≤ g) (hg₁ : g ≤ 1) (hL : 1 ≤ L)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hCj : 0 ≤ Cj) (hJ : 0 ≤ J) :
    let b := A*g^2
    let Q := A*Γ*g^2
    let Z := A*Γ*g^4
    let S := (8+m)*A^2
    let D₀ := S*(Γ^2*g^3+g^2*R^2)
    let D₁ := S*Γ^2*g^2
    let F₀ := C₀*D₀+J*C₁*(2*Z+3*b^2+R^2*b)+(1+J)*Cj*L^(-3:ℝ)
    let F₁ := C₀*(D₁+Q+b*J)+J*C₁*Q
    let F₂ := J*C₁*(2*b)
    let C := 1+C₀*(S+A*(1+J))+J*C₁*(3*A+3*A^2)+(1+J)*Cj+A*J
    0 ≤ C ∧ 0 ≤ F₀ ∧ 0 ≤ F₁ ∧ 0 ≤ F₂ ∧
    F₀+R^2*b*J ≤ C*(Γ^2*g^3+g^2*R^2+L^(-3:ℝ)) ∧ F₁+F₂ ≤ C*Γ^2*g^2 := by
  intro b Q Z S D₀ D₁ F₀ F₁ F₂ C
  have hAn : 0 ≤ A := zero_le_one.trans hA
  have hΓn : 0 ≤ Γ := zero_le_one.trans hΓ
  have hLd : 0 ≤ L := zero_le_one.trans hL
  have hS : 0 ≤ S := by dsimp only [S]; positivity
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hF₀ : 0 ≤ F₀ := by dsimp only [F₀,D₀,Z,b]; positivity
  have hF₁ : 0 ≤ F₁ := by dsimp only [F₁,D₁,Q,b]; positivity
  have hF₂ : 0 ≤ F₂ := by dsimp only [F₂,b]; positivity
  have hΓ₂ : Γ ≤ Γ^2 := by nlinarith only [mul_nonneg hΓn (sub_nonneg.mpr hΓ)]
  have hone : (1:ℝ) ≤ Γ^2 := hΓ.trans hΓ₂
  have hg₄ : g^4 ≤ g^3 := by
    have h := mul_le_mul_of_nonneg_left hg₁ (pow_nonneg hg 3)
    nlinarith only [h]
  have hQ_le : Q ≤ A*(Γ^2*g^2) := by
    dsimp only [Q]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΓ₂ hAn) (sq_nonneg _)).trans_eq (by ring)
  have hZ_le : Z ≤ A*(Γ^2*g^3) := by
    dsimp only [Z]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hΓ₂ hAn) hg₄ (pow_nonneg hg _) (by positivity)).trans_eq (by ring)
  have hb₁ : b ≤ A*(Γ^2*g^2) := by
    dsimp only [b]
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (sq_nonneg _) hone) hAn
  have hb₂ : b^2 ≤ A^2*(Γ^2*g^3) := by
    dsimp only [b]
    rw [mul_pow,← pow_mul]
    exact mul_le_mul_of_nonneg_left (hg₄.trans (le_mul_of_one_le_left (pow_nonneg hg _) hone)) (sq_nonneg _)
  have hC₀S : C₀*S ≤ C := by
    dsimp only [C]
    have h₀ : 0 ≤ C₀*(A*(1+J)) := by positivity
    have h₁ : 0 ≤ J*C₁*(3*A+3*A^2) := by positivity
    have h₂ : 0 ≤ (1+J)*Cj := by positivity
    have h₃ : 0 ≤ A*J := by positivity
    linarith only [h₀,h₁,h₂,h₃]
  have hCoeff₀ : C₀*S+J*C₁*(2*A+3*A^2) ≤ C := by
    dsimp only [C]
    have h₀ : 0 ≤ C₀*(A*(1+J)) := by positivity
    have h₁ : 0 ≤ J*C₁*A := by positivity
    have h₂ : 0 ≤ (1+J)*Cj := by positivity
    have h₃ : 0 ≤ A*J := by positivity
    linarith only [h₀,h₁,h₂,h₃]
  have hCoeffR : C₀*S+J*C₁*A+A*J ≤ C := by
    dsimp only [C]
    have h₀ : 0 ≤ C₀*(A*(1+J)) := by positivity
    have h₁ : 0 ≤ J*C₁*(2*A+3*A^2) := by positivity
    have h₂ : 0 ≤ (1+J)*Cj := by positivity
    linarith only [h₀,h₁,h₂]
  have hCoeffT : (1+J)*Cj ≤ C := by
    dsimp only [C]
    have h₀ : 0 ≤ C₀*(S+A*(1+J)) := by positivity
    have h₁ : 0 ≤ J*C₁*(3*A+3*A^2) := by positivity
    have h₂ : 0 ≤ A*J := by positivity
    linarith only [h₀,h₁,h₂]
  have hCoeff₁ : C₀*(S+A+A*J)+J*C₁*(3*A) ≤ C := by
    dsimp only [C]
    have h₀ : 0 ≤ J*C₁*(3*A^2) := by positivity
    have h₁ : 0 ≤ (1+J)*Cj := by positivity
    have h₂ : 0 ≤ A*J := by positivity
    linarith only [h₀,h₁,h₂]
  refine ⟨hC,hF₀,hF₁,hF₂,?_,?_⟩
  · have h₀ := mul_le_mul_of_nonneg_left hZ_le (show 0 ≤ J*C₁*2 by positivity)
    have h₁ := mul_le_mul_of_nonneg_left hb₂ (show 0 ≤ J*C₁*3 by positivity)
    have h₂ := mul_le_mul_of_nonneg_right hCoeff₀ (show 0 ≤ Γ^2*g^3 by positivity)
    have h₃ := mul_le_mul_of_nonneg_right hCoeffR (show 0 ≤ g^2*R^2 by positivity)
    have h₄ := mul_le_mul_of_nonneg_right hCoeffT (Real.rpow_nonneg hLd (-3:ℝ))
    calc
      _ = (C₀*S*(Γ^2*g^3)+J*C₁*2*Z+J*C₁*3*b^2)+
          (C₀*S+J*C₁*A+A*J)*(g^2*R^2)+(1+J)*Cj*L^(-3:ℝ) := by dsimp only [F₀,D₀,b]; ring
      _ ≤ (C₀*S+J*C₁*(2*A+3*A^2))*(Γ^2*g^3)+
          (C₀*S+J*C₁*A+A*J)*(g^2*R^2)+(1+J)*Cj*L^(-3:ℝ) := by
        apply add_le_add_right
        apply add_le_add_right
        exact (add_le_add (add_le_add_left h₀ _) h₁).trans_eq (by ring)
      _ ≤ C*(Γ^2*g^3+g^2*R^2+L^(-3:ℝ)) := (add_le_add (add_le_add h₂ h₃) h₄).trans_eq (by ring)
  · have h₀ := mul_le_mul_of_nonneg_left hQ_le (show 0 ≤ C₀+J*C₁ by positivity)
    have h₁ := mul_le_mul_of_nonneg_left hb₁ (show 0 ≤ C₀*J+2*J*C₁ by positivity)
    have h₂ := mul_le_mul_of_nonneg_right hCoeff₁ (show 0 ≤ Γ^2*g^2 by positivity)
    dsimp only [F₁,F₂,D₁]
    linarith only [h₀,h₁,h₂]

end FixedMass
