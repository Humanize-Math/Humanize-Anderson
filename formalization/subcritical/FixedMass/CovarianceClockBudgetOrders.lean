import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Combining the orders of the scalar covariance errors after
backward integration of the mean mass. -/

noncomputable section
namespace FixedMass

set_option maxHeartbeats 1300000 in
theorem covarianceClockBudget_of_orders {C Λ g L S τ H K M E₀ E₁ W₀ W₁ Jₕ Jᵦ A I : ℝ}
    (hC : 1 ≤ C) (hΛ : 1 ≤ Λ) (hg : 0 ≤ g) (hg₁ : g ≤ 1) (hτ : 0 ≤ τ) (hS : 0 ≤ S) (hSL : S ≤ L)
    (hH : 0 ≤ H ∧ H ≤ C) (hK : 0 ≤ K ∧ K ≤ C) (hM : 0 ≤ M ∧ M ≤ C*g^2)
    (hE₀ : 0 ≤ E₀ ∧ E₀ ≤ C*(Λ*g^4+τ*g^2)) (hE₁ : 0 ≤ E₁ ∧ E₁ ≤ C*Λ*g^2)
    (hW₀ : 0 ≤ W₀ ∧ W₀ ≤ C*(Λ*g^5+τ*g^4)) (hW₁ : 0 ≤ W₁ ∧ W₁ ≤ C*Λ*g^4)
    (hJₕ : 0 ≤ Jₕ ∧ Jₕ ≤ C*g^4) (hJᵦ : Jᵦ ≤ C*L^(-3:ℝ))
    (hA : 0 ≤ A ∧ A ≤ C*g^2) (hI : I ≤ C*Λ*g^3) :
    (H*W₀+8*M*(E₀/2+Jₕ)+K*τ*M^2)*S+H*W₁+2*M*E₁+4*M*A+Jᵦ+I ≤
      (16*C^3)*(Λ*(L*g^5+g^4+g^3)+L*g^4*τ+L^(-3:ℝ)) := by
  obtain ⟨hH₀,hH⟩ := hH
  obtain ⟨hK₀,hK⟩ := hK
  obtain ⟨hM₀,hM⟩ := hM
  obtain ⟨hE₀₀,hE₀⟩ := hE₀
  obtain ⟨hE₁₀,hE₁⟩ := hE₁
  obtain ⟨hW₀₀,hW₀⟩ := hW₀
  obtain ⟨hW₁₀,hW₁⟩ := hW₁
  obtain ⟨hJₕ₀,hJₕ⟩ := hJₕ
  obtain ⟨hA₀,hA⟩ := hA
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  have hΛ₀ : 0 ≤ Λ := zero_le_one.trans hΛ
  have hL : 0 ≤ L := hS.trans hSL
  have hCg : 0 ≤ C*g^2 := by positivity
  have hC₂ : C^2 ≤ C^3 := pow_le_pow_right₀ hC (by decide)
  have hC₁ : C ≤ C^3 := (pow_one C).symm.le.trans (pow_le_pow_right₀ hC (by decide))
  have h56 : g^6 ≤ g^5 := pow_le_pow_of_le_one hg hg₁ (by decide)
  have hgΛ (k : ℕ) : g^k ≤ Λ*g^k := le_mul_of_one_le_left (pow_nonneg hg _) hΛ
  have hBulk : H*W₀+8*M*(E₀/2+Jₕ)+K*τ*M^2 ≤ (16*C^3)*(Λ*g^5+τ*g^4) := by
    have h₁ := mul_le_mul hH hW₀ hW₀₀ hC₀
    have h₂ : (8*M)*(E₀/2+Jₕ) ≤ (8*(C*g^2))*(C*(Λ*g^4+τ*g^2)/2+C*g^4) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hM (by norm_num))
        (add_le_add (div_le_div_of_nonneg_right hE₀ (by norm_num)) hJₕ)
        (by positivity) (by positivity)
    have h₃ : K*τ*M^2 ≤ (C*τ)*(C*g^2)^2 :=
      mul_le_mul (mul_le_mul_of_nonneg_right hK hτ) (pow_le_pow_left₀ hM₀ hM 2)
        (sq_nonneg _) (mul_nonneg hC₀ hτ)
    have h4 : C^2*(Λ*g^6) ≤ C^3*(Λ*g^5) :=
      mul_le_mul hC₂ (mul_le_mul_of_nonneg_left h56 hΛ₀) (by positivity) (pow_nonneg hC₀ _)
    have h5 : C^2*g^6 ≤ C^3*(Λ*g^5) :=
      mul_le_mul hC₂ (h56.trans (hgΛ 5)) (by positivity) (pow_nonneg hC₀ _)
    have h6 := mul_le_mul_of_nonneg_right hC₂ (by positivity : 0 ≤ τ*g^4)
    have h7 := mul_le_mul_of_nonneg_right hC₂ (by positivity : 0 ≤ Λ*g^5)
    have h8 : 0 ≤ C^3*(Λ*g^5) := by positivity
    have h9 : 0 ≤ C^3*(τ*g^4) := by positivity
    nlinarith only [h₁,h₂,h₃,h4,h5,h6,h7,h8,h9]
  have hStart : H*W₁+2*M*E₁+4*M*A ≤ (16*C^3)*(Λ*g^4) := by
    have h1 := mul_le_mul hH hW₁ hW₁₀ hC₀
    have h2 := mul_le_mul (mul_le_mul_of_nonneg_left hM (by norm_num : (0:ℝ) ≤ 2)) hE₁ hE₁₀
      (mul_nonneg (by norm_num) hCg)
    have h3 := mul_le_mul (mul_le_mul_of_nonneg_left hM (by norm_num : (0:ℝ) ≤ 4)) hA hA₀
      (mul_nonneg (by norm_num) hCg)
    have h4 := mul_le_mul_of_nonneg_right hC₂ (by positivity : 0 ≤ Λ*g^4)
    have h5 := mul_le_mul hC₂ (hgΛ 4) (by positivity) (pow_nonneg hC₀ 3)
    have h6 : 0 ≤ C^3*(Λ*g^4) := by positivity
    nlinarith only [h1,h2,h3,h4,h5,h6]
  have hK₁ : C ≤ 16*C^3 := hC₁.trans (le_mul_of_one_le_left (pow_nonneg hC₀ 3) (by norm_num))
  have hS' := mul_le_mul hBulk hSL hS (by positivity)
  have hI₀ : I ≤ C*(Λ*g^3) := hI.trans_eq (by ring)
  have hI' := hI₀.trans (mul_le_mul_of_nonneg_right hK₁ (by positivity : 0 ≤ Λ*g^3))
  have hJ' := hJᵦ.trans (mul_le_mul_of_nonneg_right hK₁ (Real.rpow_nonneg hL _))
  nlinarith only [hStart,hS',hI',hJ']

end FixedMass
