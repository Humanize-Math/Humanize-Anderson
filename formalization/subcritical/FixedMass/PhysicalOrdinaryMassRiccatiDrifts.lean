import FixedMass.PhysicalCovarianceRiccatiError
import FixedMass.PhysicalOrdinaryMassValidDrifts

/-! The two scalar equations in the backward mean and forward covariance
coordinates, including their physical small-radius errors. -/

open MeasureTheory PAM4D Set
open scoped FixedMass Classical

noncomputable section
namespace FixedMass

theorem heatImageError_le_time {τ : ℝ} (hτ : 0 < τ) :
    Real.exp (-(16*τ)⁻¹) ≤ 16*τ := by
  let x := 16*τ
  have hx : 0 < x := mul_pos (by norm_num) hτ
  have hE : x⁻¹ ≤ Real.exp x⁻¹ := by
    have h := Real.add_one_le_exp (x⁻¹)
    linarith
  change Real.exp (-(x⁻¹)) ≤ x
  rw [Real.exp_neg]
  simpa only [inv_inv] using (inv_le_inv₀ (Real.exp_pos (x⁻¹)) (inv_pos.mpr hx)).2 hE

set_option maxHeartbeats 850000 in
theorem exists_covarianceDerivative_riccati_defect_le :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {m τ H W : ℝ} (a b db : ℂ), 0 ≤ m → 0 < τ → τ ≤ 1/2 →
      ‖db-(Real.exp (-(m*τ)) : ℂ)*
        ((8*taggedHeatI 1 τ+4*taggedHeatJ 1 τ : ℝ)*b^2+8*a*b)‖ ≤ H*W →
      ‖db-(rgCoefficient : ℂ)*b^2‖ ≤
        H*W+8*‖a+(heatContractionConstant : ℝ)*b‖*‖b‖+K*(1+m)*τ*‖b‖^2 := by
  obtain ⟨C,hC,h⟩ := exists_physicalCovariancePrincipal_riccati_error_le
  have hκ : 0 ≤ rgCoefficient := by
    rw [rgCoefficient_eq_heatContraction]
    exact mul_nonneg (by norm_num) heatContractionConstant_pos.le
  let K := 192*C+rgCoefficient
  refine ⟨K,add_nonneg (mul_nonneg (by norm_num) hC) hκ,?_⟩
  intro m τ H W a b db hm hτ hMax hDb
  let F : ℂ := (Real.exp (-(m*τ)) : ℂ)*
    ((8*taggedHeatI 1 τ+4*taggedHeatJ 1 τ : ℝ)*b^2+8*a*b)
  have h1 : 12*C*Real.exp (-(16*τ)⁻¹)+rgCoefficient*(m*τ) ≤ K*(1+m)*τ := by
    have h0 := mul_le_mul_of_nonneg_left (heatImageError_le_time hτ) (mul_nonneg (by norm_num) hC : 0 ≤ 12*C)
    dsimp only [K]
    nlinarith only [h0,mul_nonneg (mul_nonneg hC hm) hτ.le,mul_nonneg hκ hτ.le]
  have h2 := (h a b hm hτ hMax).trans
    (add_le_add_left (mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖b‖)) _)
  calc
    ‖db-(rgCoefficient : ℂ)*b^2‖ = ‖(db-F)+(F-(rgCoefficient : ℂ)*b^2)‖ := by ring_nf
    _ ≤ ‖db-F‖+‖F-(rgCoefficient : ℂ)*b^2‖ := norm_add_le _ _
    _ ≤ _ := (add_le_add hDb h2).trans_eq (by ring)

theorem backwardMeanDerivative_defect_le {m τ C K Z : ℝ} {a b da db : ℂ}
    (hτ : 0 < τ) (hK : 0 ≤ K)
    (ha : ‖da-(2*a+(2*heatContractionConstant : ℝ)*b)‖ ≤
      C*Z+(K*Real.exp (-(16*τ)⁻¹)+2*heatContractionConstant*(m*τ))*‖b‖+2*‖a‖^2) :
    ‖da+(heatContractionConstant : ℝ)*db-2*(a+(heatContractionConstant : ℝ)*b)‖ ≤
      C*Z+(16*K+2*heatContractionConstant*m)*τ*‖b‖+2*‖a‖^2+heatContractionConstant*‖db‖ := by
  let I₀ := heatContractionConstant
  have he : da+(I₀ : ℂ)*db-2*(a+(I₀ : ℂ)*b) =
      (da-(2*a+(2*I₀ : ℝ)*b))+(I₀ : ℂ)*db := by push_cast; ring
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine ha.trans (add_le_add_right (add_le_add_left (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) _) _)
    calc
      K*Real.exp (-(16*τ)⁻¹)+2*I₀*(m*τ) ≤ K*(16*τ)+2*I₀*(m*τ) :=
        add_le_add_right (mul_le_mul_of_nonneg_left (heatImageError_le_time hτ) hK) _
      _ = _ := by ring
  · rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg heatContractionConstant_pos.le]

end FixedMass
