import FixedMass.PhysicalCoupledPoissonErrorBudget
import FixedMass.PhysicalInverseLocalTransfer

/-! Polynomial scale bounds specialized to the manuscript's
coupling and absorption. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators FixedMass Topology

namespace FixedMass
noncomputable section

theorem coupling_sq_eq_of_logCutoff_nonneg {strength ε : ℝ} (hL : 0 ≤ logCutoff ε) :
    coupling strength ε ^ 2 = strength^2/logCutoff ε := by
  rw [coupling,div_pow,Real.sq_sqrt hL]

theorem physicalPoisson_coupling_inverse_sq_le {strength ε : ℝ} (hL : 1 ≤ logCutoff ε) :
    ((coupling strength ε^2)^2)⁻¹ + 1 ≤
      ((strength^2)⁻¹^2+1)*(logCutoff ε)^2 := by
  have hL₀ : 0 ≤ logCutoff ε := zero_le_one.trans hL
  have hL₂ : 1 ≤ (logCutoff ε)^2 := one_le_pow₀ hL
  rw [coupling_sq_eq_of_logCutoff_nonneg hL₀,div_pow,inv_div,div_eq_mul_inv,← inv_pow]
  nlinarith only [hL₂]

theorem countScore_polynomial_bound {L A N vMin δ : ℝ}
    (hL : 1 ≤ L) (hV : 0 < vMin) (hδ : 0 < δ) (hN : 0 ≤ N) :
    L/vMin+(8+32*Real.exp 2)/δ+(8*(A*L)^2/δ)*(2*(N*L^7)) ≤
      (vMin⁻¹+(8+32*Real.exp 2)/δ+(8*A^2/δ)*(2*N))*L^9 := by
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  have h9 : 1 ≤ L^9 := one_le_pow₀ hL
  have h19 : L ≤ L^9 := by
    simpa only [pow_one] using (pow_le_pow_right₀ hL (by decide : (1 : ℕ) ≤ 9))
  have hB₀ : L/vMin ≤ vMin⁻¹*L^9 := by
    rw [div_eq_mul_inv,mul_comm L]
    exact mul_le_mul_of_nonneg_left h19 (by positivity)
  have hB₁ : (8+32*Real.exp 2)/δ ≤ ((8+32*Real.exp 2)/δ)*L^9 :=
    le_mul_of_one_le_right (by positivity) h9
  calc
    _ ≤ vMin⁻¹*L^9+((8+32*Real.exp 2)/δ)*L^9+(8*(A*L)^2/δ)*(2*(N*L^7)) :=
      add_le_add_right (add_le_add hB₀ hB₁) _
    _ = _ := by ring

theorem countScore_second_moment_bound {L A vMin vMax δ T D : ℝ}
    (hL : 1 ≤ L) (hV : 0 < vMin) (hδ : 0 < δ) (hT : 0 ≤ T) (hD : 0 ≤ D) :
    3*((8*Real.exp (vMax/2))/vMin^2+((8+32*Real.exp 2)/δ)^2+
      (8*(A*L)^2/δ)^2*(9*(T^2*(D^2+D)*L^6*Real.exp (8*L)))) ≤
      (3*((8*Real.exp (vMax/2))/vMin^2+((8+32*Real.exp 2)/δ)^2+
        (8*A^2/δ)^2*(9*(T^2*(D^2+D)))))*L^10*Real.exp (8*L) := by
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  have hE : 1 ≤ L^10*Real.exp (8*L) := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hL)
    (Real.one_le_exp (by positivity))
  let C₀ := (8*Real.exp (vMax/2))/vMin^2+((8+32*Real.exp 2)/δ)^2
  have hC₀ : 0 ≤ C₀ := by unfold C₀; positivity
  have h := le_mul_of_one_le_right hC₀ hE
  change 3*(C₀+(8*(A*L)^2/δ)^2*(9*(T^2*(D^2+D)*L^6*Real.exp (8*L)))) ≤
    (3*(C₀+(8*A^2/δ)^2*(9*(T^2*(D^2+D)))))*L^10*Real.exp (8*L)
  exact (mul_le_mul_of_nonneg_left (add_le_add_right h _) (by norm_num : (0 : ℝ) ≤ 3)).trans_eq (by ring)

theorem coupledPoisson_exceptional_tail_bound {L vMax C : ℝ} (hV : 0 < vMax) (hC : 0 ≤ C) :
    2*Real.exp (-(L^2/(2*vMax)))+2*(C*Real.exp (-(L^2/2))) ≤
      (2+2*C)*Real.exp (-(min (2*vMax)⁻¹ (1/2)*L^2)) := by
  let β := min (2*vMax)⁻¹ (1/2)
  have h₀ : Real.exp (-(L^2/(2*vMax))) ≤ Real.exp (-(β*L^2)) := by
    apply Real.exp_le_exp.mpr
    rw [div_eq_mul_inv,mul_comm (L^2)]
    exact neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
  have h₁ : Real.exp (-(L^2/2)) ≤ Real.exp (-(β*L^2)) := by
    apply Real.exp_le_exp.mpr
    rw [show -(L^2/2) = -((1/2)*L^2) by ring]
    exact neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))
  exact (add_le_add (mul_le_mul_of_nonneg_left h₀ (by norm_num))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₁ hC) (by norm_num))).trans_eq (by ring)

theorem physicalPoisson_main_prefactor_le {strength ε H H₀ K F a r : ℝ}
    (hStrength : 0 < strength) (hL : 1 ≤ logCutoff ε) (hH : 0 ≤ H) (hH₀ : 0 ≤ H₀)
    (hBudget : H ≤ H₀*(logCutoff ε)^9) (hK : 0 ≤ K) (hF : 0 ≤ F) (hr : 0 ≤ r) (hr₁ : r ≤ 1) :
    let L := logCutoff ε
    let g := coupling strength ε
    (2*(1+10*L*H)*localTransferConstant 2 K/(g^2))*L^2*(Real.sqrt a)^4*
      (((g^2)⁻¹)^2+r^4)*F ≤
      ((2*(1+10*H₀)*localTransferConstant 2 K/strength^2)*(Real.sqrt a)^4*
        ((strength^2)⁻¹^2+1)*F)*L^15 := by
  intro L g
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  have h10 : 1 ≤ L^10 := one_le_pow₀ hL
  have hTop : 1+10*L*H ≤ (1+10*H₀)*L^10 := by
    have h := mul_le_mul_of_nonneg_left hBudget (show 0 ≤ 10*L by positivity)
    change 10*L*H ≤ 10*L*(H₀*L^9) at h
    linarith only [h,h10]
  have hC : 0 ≤ localTransferConstant 2 K := by unfold localTransferConstant; positivity
  have hAbs : ((g^2)⁻¹)^2+r^4 ≤ ((strength^2)⁻¹^2+1)*L^2 := by
    rw [show ((g^2)⁻¹)^2 = ((g^2)^2)⁻¹ from inv_pow _ _]
    have h := physicalPoisson_coupling_inverse_sq_le (strength := strength) hL
    have hr₄ : r^4 ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ hr hr₁ 4
    exact (add_le_add_left hr₄ _).trans h
  have hCg : (2*(1+10*L*H)*localTransferConstant 2 K/(g^2)) ≤
      (2*(1+10*H₀)*localTransferConstant 2 K/strength^2)*L^11 := by
    unfold g
    rw [coupling_sq_eq_of_logCutoff_nonneg hL₀,div_div_eq_mul_div]
    refine (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hTop (by norm_num)) hC) hL₀)
      (sq_nonneg strength)).trans_eq ?_
    ring
  calc
    _ ≤ ((2*(1+10*H₀)*localTransferConstant 2 K/strength^2)*L^11)*L^2*(Real.sqrt a)^4*
        (((strength^2)⁻¹^2+1)*L^2)*F := by gcongr
    _ = _ := by ring

end
end FixedMass
