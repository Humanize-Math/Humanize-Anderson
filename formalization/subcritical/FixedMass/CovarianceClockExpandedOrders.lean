import FixedMass.CovarianceClockBudgetOrders
import FixedMass.CovarianceCoefficient

/-! Orders of the explicit scalar budget from the physical arity
estimates and the projected covariance transient. -/

noncomputable section
namespace FixedMass

set_option maxHeartbeats 2300000 in
theorem covarianceClock_expanded_orders
    {C Λ g L S τ m A M Q₁ Q₂ Q₃ Q₄ Z₀ Z₁ I J₃ Jm Cb C₃ K H Kb Cq hT initErr : ℝ}
    (hC : 1 ≤ C) (hΛ : 1 ≤ Λ) (hg : 0 ≤ g) (hg₁ : g ≤ 1) (hSmall : Λ*g ≤ 1)
    (hS : 0 ≤ S) (hSL : S ≤ L) (hτ : 0 ≤ τ)
    (hm : 0 ≤ m ∧ 1+m ≤ C)
    (hA : 0 ≤ A ∧ A ≤ C*g^2) (hM : 0 ≤ M ∧ M ≤ C*g^2)
    (hQ₁ : 0 ≤ Q₁ ∧ Q₁ ≤ C*Λ*g) (hQ₂ : 0 ≤ Q₂ ∧ Q₂ ≤ C*g^2)
    (hQ₃ : 0 ≤ Q₃ ∧ Q₃ ≤ C*Λ*g^4) (hQ₄ : 0 ≤ Q₄ ∧ Q₄ ≤ C*Λ*g^5)
    (hZ₀ : 0 ≤ Z₀ ∧ Z₀ ≤ C*Λ^2*g^4) (hZ₁ : 0 ≤ Z₁ ∧ Z₁ ≤ C*Λ*g^2)
    (hI : 0 ≤ I ∧ I ≤ C*Λ*g^4)
    (hJ₃ : 0 ≤ J₃ ∧ J₃ ≤ C*g^5) (hJm : 0 ≤ Jm ∧ Jm ≤ C*g^4 ∧ Jm ≤ C*L^(-3:ℝ))
    (hCb : 0 ≤ Cb ∧ Cb ≤ C) (hC₃ : 0 ≤ C₃ ∧ C₃ ≤ C) (hK : 0 ≤ K ∧ K ≤ C)
    (hH : 0 ≤ H ∧ H ≤ C) (hKb : 0 ≤ Kb ∧ Kb ≤ C) (hCq : 0 ≤ Cq ∧ Cq ≤ C)
    (hHeat : 2*heatContractionConstant ≤ C) (hhT : 0 ≤ hT ∧ hT ≤ C*g^2)
    (hInit : initErr ≤ C*Λ*g^3) :
    let D := Cb*(Q₃+A*M+(1+m)*M^2)
    let B₂ := 2*Q₂+3*(Z₀+Z₁)
    let W₀ := C₃*(Q₄+Q₁*Q₃+Z₀*B₂+(m*τ)*M^2+2*M*D)/2+J₃
    let W₁ := I+C₃*(Z₁*B₂)
    let E₀ := Cq*Z₀+(16*K+2*heatContractionConstant*m)*τ*M+2*A^2+heatContractionConstant*D
    let E₁ := Cq*Z₁
    (H*W₀+8*M*(E₀/2+Jm)+Kb*(1+m)*τ*M^2)*S+H*W₁+2*M*E₁+4*M*hT+Jm+initErr ≤
      16*(32*C^6)^3*(Λ^2*(L*g^5+g^4+g^3)+L*g^4*τ+L^(-3:ℝ)) := by
  intro D B₂ W₀ W₁ E₀ E₁
  have hm₀ := hm.1
  have hA₀ := hA.1
  have hM₀ := hM.1
  have hQ₁₀ := hQ₁.1
  have hQ₂₀ := hQ₂.1
  have hQ₃₀ := hQ₃.1
  have hQ₄₀ := hQ₄.1
  have hZ₀₀ := hZ₀.1
  have hZ₁₀ := hZ₁.1
  have hI₀ := hI.1
  have hJ₃₀ := hJ₃.1
  have hCb₀ := hCb.1
  have hC₃₀ := hC₃.1
  have hK₀ := hK.1
  have hCq₀ := hCq.1
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  have hΛ₀ : 0 ≤ Λ := zero_le_one.trans hΛ
  have hHeat₀ := heatContractionConstant_pos.le
  have hHeat₁ : heatContractionConstant ≤ C := by linarith only [hHeat,hHeat₀]
  have hm' : m ≤ C := by linarith only [hm.2]
  let C' := 32*C^6
  have hC' : 1 ≤ C' := by
    dsimp only [C']
    exact (one_le_pow₀ hC).trans (le_mul_of_one_le_left (pow_nonneg hC₀ _) (by norm_num))
  have hCp (j : ℕ) (hj : j ≤ 5) : C^j ≤ C^5 := pow_le_pow_right₀ hC hj
  have hCC : C ≤ C^5 := (pow_one C).symm.le.trans (hCp 1 (by decide))
  have hCL : C ≤ C' := (hCC.trans (pow_le_pow_right₀ hC (by decide : 5 ≤ 6))).trans (le_mul_of_one_le_left (pow_nonneg hC₀ _) (by norm_num))
  have hΛ₂ : Λ ≤ Λ^2 := (pow_one Λ).symm.le.trans (pow_le_pow_right₀ hΛ (by decide))
  have hΛg₂ : Λ*g^2 ≤ 1 := by
    rw [pow_two,← mul_assoc]
    exact mul_le_one₀ hSmall hg hg₁
  have hZ₀' : Z₀ ≤ C*Λ*g^2 := by
    refine hZ₀.2.trans ?_
    rw [show C*Λ^2*g^4 = (Λ*g^2)*(C*Λ*g^2) by ring]
    exact mul_le_of_le_one_left (by positivity) hΛg₂
  have hD₀ : 0 ≤ D := by dsimp only [D]; positivity
  have hD : D ≤ 3*C^4*Λ*g^4 := by
    have hAM := mul_le_mul hA.2 hM.2 hM.1 (by positivity : 0 ≤ C*g^2)
    have hMM := mul_le_mul hm.2 (pow_le_pow_left₀ hM.1 hM.2 2) (sq_nonneg _) hC₀
    have hA' : A*M ≤ C^3*Λ*g^4 := hAM.trans (by
      have h' : C^2 ≤ C^3 := pow_le_pow_right₀ hC (by decide)
      have hh := mul_le_mul h' (le_mul_of_one_le_left (pow_nonneg hg 4) hΛ) (pow_nonneg hg 4) (pow_nonneg hC₀ 3)
      exact (by ring : C*g^2*(C*g^2) = C^2*g^4).le.trans (hh.trans_eq (by ring)))
    have hM' : (1+m)*M^2 ≤ C^3*Λ*g^4 := hMM.trans
      ((by ring : C*(C*g^2)^2 = C^3*g^4).le.trans
        ((mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (pow_nonneg hg 4) hΛ) (pow_nonneg hC₀ 3)).trans_eq (by ring)))
    have hQ' : Q₃ ≤ C^3*Λ*g^4 := by
      have hh : C ≤ C^3 := (pow_one C).symm.le.trans (pow_le_pow_right₀ hC (by decide))
      exact hQ₃.2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh hΛ₀) (pow_nonneg hg _))
    change Cb*(Q₃+A*M+(1+m)*M^2) ≤ _
    have hh := mul_le_mul hCb.2 (add_le_add (add_le_add hQ' hA') hM') (by positivity) hC₀
    nlinarith only [hh]
  have hB₂₀ : 0 ≤ B₂ := by dsimp only [B₂]; positivity
  have hB₂ : B₂ ≤ 8*C*Λ*g^2 := by
    have hq := hQ₂.2.trans (le_mul_of_one_le_left (show 0 ≤ C*g^2 by positivity) hΛ)
    dsimp only [B₂]
    nlinarith only [hq,hZ₀',hZ₁.2]
  have hQ13 := mul_le_mul hQ₁.2 hQ₃.2 hQ₃.1 (by positivity : 0 ≤ C*Λ*g)
  have hZB := mul_le_mul hZ₀.2 hB₂ hB₂₀ (by positivity : 0 ≤ C*Λ^2*g^4)
  have hZB' : Z₀*B₂ ≤ 8*C^2*(Λ^2*g^5) := hZB.trans (by
    rw [show C*Λ^2*g^4*(8*C*Λ*g^2) = (Λ*g)*(8*C^2*(Λ^2*g^5)) by ring]
    exact mul_le_of_le_one_left (by positivity) hSmall)
  have hMD := mul_le_mul hM.2 hD hD₀ (by positivity : 0 ≤ C*g^2)
  have hMD' : M*D ≤ 3*C^5*(Λ^2*g^5) := hMD.trans (by
    rw [show C*g^2*(3*C^4*Λ*g^4) = (3*C^5)*(Λ*g^6) by ring]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hΛ₂ (pow_le_pow_of_le_one hg hg₁ (by decide))
      (pow_nonneg hg 6) (pow_nonneg hΛ₀ 2)) (by positivity))
  have hZB₁ := mul_le_mul hZ₁.2 hB₂ hB₂₀ (by positivity : 0 ≤ C*Λ*g^2)
  have hW₁ : W₁ ≤ C'*(Λ^2*g^4) := by
    have hP := mul_le_mul hC₃.2 hZB₁ (mul_nonneg hZ₁.1 hB₂₀) hC₀
    have hi : I ≤ C*Λ^2*g^4 :=
      hI.2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΛ₂ hC₀) (pow_nonneg hg 4))
    have h3 := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC (by decide : 3 ≤ 6)) (by positivity : 0 ≤ Λ^2*g^4)
    have h1 := mul_le_mul_of_nonneg_right (hCC.trans (pow_le_pow_right₀ hC (by decide : 5 ≤ 6)))
      (by positivity : 0 ≤ Λ^2*g^4)
    dsimp only [W₁,C']
    nlinarith only [hP,hi,h3,h1,show 0 ≤ C^6*(Λ^2*g^4) by positivity]
  have hMτ : m*τ*M^2 ≤ C^3*(τ*g^4) := by
    exact (mul_le_mul (mul_le_mul_of_nonneg_right hm' hτ) (pow_le_pow_left₀ hM.1 hM.2 2)
      (sq_nonneg _) (by positivity)).trans_eq (by ring)
  have hQ4 := hQ₄.2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΛ₂ hC₀) (pow_nonneg hg 5))
  have hW₀₀ : 0 ≤ W₀ := by dsimp only [W₀]; positivity
  have hW₀ : W₀ ≤ 20*C^6*(Λ^2*g^5+τ*g^4) := by
    have hBulk := add_le_add (add_le_add (add_le_add (add_le_add hQ4 hQ13) hZB') hMτ)
      (mul_le_mul_of_nonneg_left hMD' (by norm_num : (0:ℝ) ≤ 2))
    have hh := mul_le_mul hC₃.2 hBulk (by positivity) hC₀
    have hj : J₃ ≤ C*(Λ^2*g^5) := hJ₃.2.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (pow_nonneg hg 5)
      (one_le_pow₀ hΛ)) hC₀)
    have hp (k : ℕ) (hk : k ≤ 6) : C^k*(Λ^2*g^5) ≤ C^6*(Λ^2*g^5) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC hk) (by positivity)
    have hτ' := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC (by decide : 4 ≤ 6)) (by positivity : 0 ≤ τ*g^4)
    let X := Λ^2*g^5
    let Y := τ*g^4
    have hX : 0 ≤ C^6*X := by dsimp only [X]; positivity
    have hY : 0 ≤ C^6*Y := by dsimp only [Y]; positivity
    have hP₁ : C*X ≤ C^6*X := by simpa only [pow_one] using hp 1 (by decide : (1:ℕ) ≤ 6)
    have hP₂ : C^2*X ≤ C^6*X := hp 2 (by decide)
    have hP₃ : C^3*X ≤ C^6*X := hp 3 (by decide)
    have hSource : C₃*(Q₄+Q₁*Q₃+Z₀*B₂+(m*τ)*M^2+2*M*D) ≤ 16*(C^6*X)+C^6*Y := by
      calc
        _ ≤ C^2*X+9*(C^3*X)+C^4*Y+6*(C^6*X) := by
          rw [mul_assoc (2:ℝ) M D]
          refine hh.trans_eq ?_
          dsimp only [X,Y]
          ring
        _ ≤ C^6*X+9*(C^6*X)+C^6*Y+6*(C^6*X) := by
          exact add_le_add_right (add_le_add (add_le_add hP₂
            (mul_le_mul_of_nonneg_left hP₃ (by norm_num))) hτ') _
        _ = _ := by ring
    have hj' : J₃ ≤ C^6*X := hj.trans hP₁
    change _ / 2 + J₃ ≤ 20*C^6*(X+Y)
    exact (add_le_add (div_le_div_of_nonneg_right hSource (by norm_num)) hj').trans
      (by linarith only [hX,hY])
  have hW₀' : W₀ ≤ C'*(Λ^2*g^5+τ*g^4) := hW₀.trans
    (mul_le_mul_of_nonneg_right (by dsimp only [C']; nlinarith only [pow_nonneg hC₀ 6]) (by positivity))
  have hE₀₀ : 0 ≤ E₀ := by dsimp only [E₀]; positivity
  have hE₁₀ : 0 ≤ E₁ := by dsimp only [E₁]; positivity
  have hT₂ := mul_le_mul hCq.2 hZ₀.2 hZ₀.1 hC₀
  have hu := mul_le_mul hHeat hm' hm.1 hC₀
  have hL : (16*K+2*heatContractionConstant*m)*τ*M ≤ (16*C+C^2)*C*(τ*g^2) := by
    have hh := add_le_add (mul_le_mul_of_nonneg_left hK.2 (by norm_num : (0:ℝ) ≤ 16)) hu
    exact (mul_le_mul (mul_le_mul_of_nonneg_right hh hτ) hM.2 hM.1 (by positivity)).trans_eq (by ring)
  have hAs := pow_le_pow_left₀ hA.1 hA.2 2
  have hHD := mul_le_mul hHeat₁ hD hD₀ hC₀
  have hCpow (k : ℕ) (hk : k ≤ 6) : C^k ≤ C^6 := pow_le_pow_right₀ hC hk
  have hE₀ : E₀ ≤ C'*(Λ^2*g^4+τ*g^2) := by
    have h5 := mul_le_mul (hCpow 5 (by decide)) (mul_le_mul_of_nonneg_right hΛ₂ (pow_nonneg hg 4))
      (by positivity : 0 ≤ Λ*g^4) (pow_nonneg hC₀ 6)
    have h2 := mul_le_mul_of_nonneg_right (hCpow 2 (by decide)) (by positivity : 0 ≤ Λ^2*g^4)
    have hA2 : C^2*g^4 ≤ C^2*(Λ^2*g^4) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (pow_nonneg hg 4) (one_le_pow₀ hΛ))
      (sq_nonneg C)
    have hτ₂ := mul_le_mul_of_nonneg_right (hCpow 2 (by decide)) (by positivity : 0 ≤ τ*g^2)
    have hτ₃ := mul_le_mul_of_nonneg_right (hCpow 3 (by decide)) (by positivity : 0 ≤ τ*g^2)
    dsimp only [E₀,C']
    nlinarith only [hT₂,hL,hAs,hA2,hHD,h5,h2,hτ₂,hτ₃,
      show 0 ≤ C^6*(Λ^2*g^4) by positivity,show 0 ≤ C^6*(τ*g^2) by positivity]
  have hE₁ : E₁ ≤ C'*Λ^2*g^2 := by
    refine (mul_le_mul hCq.2 hZ₁.2 hZ₁.1 hC₀).trans ?_
    have hC₂ : C^2 ≤ C' := (hCpow 2 (by decide)).trans
      (le_mul_of_one_le_left (pow_nonneg hC₀ _) (by norm_num))
    nlinarith only [mul_le_mul hC₂ (mul_le_mul_of_nonneg_right hΛ₂ (sq_nonneg g))
      (by positivity : 0 ≤ Λ*g^2) (zero_le_one.trans hC')]
  have hW₁₀ : 0 ≤ W₁ := by dsimp only [W₁]; positivity
  have hKb' : Kb*(1+m) ≤ C' :=
    (mul_le_mul hKb.2 hm.2 (by positivity) hC₀).trans ((pow_two C).symm.le.trans
      ((hCpow 2 (by decide)).trans (le_mul_of_one_le_left (pow_nonneg hC₀ _) (by norm_num))))
  have hW₁' : W₁ ≤ C'*Λ^2*g^4 := hW₁.trans_eq (by ring)
  have hInit' : initErr ≤ C'*Λ^2*g^3 :=
    hInit.trans (mul_le_mul_of_nonneg_right (mul_le_mul hCL hΛ₂ hΛ₀ (zero_le_one.trans hC')) (pow_nonneg hg _))
  have hL₀ : 0 ≤ L := hS.trans hSL
  exact covarianceClockBudget_of_orders hC' (one_le_pow₀ hΛ) hg hg₁ hτ hS hSL
    ⟨hH.1,hH.2.trans hCL⟩ ⟨mul_nonneg hKb.1 (by positivity),hKb'⟩
    ⟨hM.1,hM.2.trans (mul_le_mul_of_nonneg_right hCL (sq_nonneg _))⟩
    ⟨hE₀₀,hE₀⟩ ⟨hE₁₀,hE₁⟩ ⟨hW₀₀,hW₀'⟩ ⟨hW₁₀,hW₁'⟩
    ⟨hJm.1,hJm.2.1.trans (mul_le_mul_of_nonneg_right hCL (pow_nonneg hg _))⟩
    (hJm.2.2.trans (mul_le_mul_of_nonneg_right hCL (Real.rpow_nonneg hL₀ _)))
    ⟨hhT.1,hhT.2.trans (mul_le_mul_of_nonneg_right hCL (sq_nonneg _))⟩ hInit'

end FixedMass

