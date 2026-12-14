import FixedMass.PhysicalMarkedMeanSpatial
import FixedMass.CovarianceCoefficient
import FixedMass.NonlinearRareSupportMoments

/-! The two mixed attached covariance masses give the coefficient
`2 I₀ b j` in the marked zero mode, after the mean cancellation. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass InnerProductSpace

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def physicalMarkedMixedTreeMass (m τ : ℝ) (b j : ℂ) : ℂ :=
  (Real.exp (-(m*τ)) : ℂ)*b*j*((taggedHeatI 1 τ+taggedHeatJ 1 τ : ℝ) : ℂ)

set_option maxHeartbeats 1300000 in
theorem exists_physicalMarkedZeroMode_defect_le {m : ℝ} (hm : 0 ≤ m) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {τ : ℝ}, 0 < τ → τ ≤ 1/2 →
      ∀ a b j M₀ M₁ : ℂ,
      let E₀ := ‖M₀-physicalMarkedMixedTreeMass m τ b j‖
      let E₁ := ‖M₁-physicalMarkedMixedTreeMass m τ b j‖
      ‖4*(Real.exp (-(m*τ)) : ℂ)*a*j+M₀+M₁-2*(heatContractionConstant : ℂ)*b*j‖ ≤
        E₀+E₁+4*‖a+(heatContractionConstant : ℂ)*b‖*‖j‖+B*τ*‖b‖*‖j‖ := by
  obtain ⟨D,hD,hLoop⟩ := heatContractions_unitTorus_error
  let I₀ := heatContractionConstant
  have hI₀ : 0 ≤ I₀ := heatContractionConstant_pos.le
  let B := 64*D+2*I₀*m
  refine ⟨B,by dsimp only [B]; positivity,?_⟩
  intro τ hτ hτ₁ a b j M₀ M₁ E₀ E₁
  let c := Real.exp (-(m*τ))
  let I := taggedHeatI 1 τ+taggedHeatJ 1 τ
  let M := physicalMarkedMixedTreeMass m τ b j
  have hc : 0 ≤ c := Real.exp_nonneg _
  have hc₁ : c ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.mpr (mul_nonneg hm hτ.le))
  have hcE : |c-1| ≤ m*τ := by
    rw [abs_of_nonpos (sub_nonpos.mpr hc₁)]
    have h := Real.add_one_le_exp (-(m*τ))
    change -(m*τ)+1 ≤ c at h
    linarith only [h]
  have hLoopE : |I-3*I₀| ≤ 32*D*τ := by
    obtain ⟨hI,hJ⟩ := hLoop hτ hτ₁
    have hExp : Real.exp (-(16*τ)⁻¹) ≤ 16*τ := by
      have h := exp_neg_mul_le_nat_ratio_pow (inv_pos.mpr (show 0 < 16*τ by positivity))
        (p := 1) (by decide)
      simpa only [Nat.cast_one,pow_one,one_div,inv_inv] using h
    have h := mul_le_mul_of_nonneg_left hExp hD
    calc
      _ = |(taggedHeatI 1 τ-I₀)+(taggedHeatJ 1 τ-2*I₀)| := by congr 1; dsimp only [I]; ring
      _ ≤ |taggedHeatI 1 τ-I₀|+|taggedHeatJ 1 τ-2*I₀| := abs_add_le _ _
      _ ≤ _ := by dsimp only [I₀] at *; linarith only [hI,hJ,h]
  let R₀ := M₀-M
  let R₁ := M₁-M
  let R₂ := 4*(c:ℂ)*(a+(I₀:ℂ)*b)*j
  let R₃ := 2*(c:ℂ)*b*j*((I:ℂ)-3*(I₀:ℂ))
  let R₄ := 2*(I₀:ℂ)*((c:ℂ)-1)*b*j
  have hR₂ : ‖R₂‖ ≤ 4*‖a+(heatContractionConstant:ℂ)*b‖*‖j‖ := by
    dsimp only [R₂,I₀]
    rw [norm_mul,norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg hc]
    norm_num only [Complex.norm_ofNat]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (by norm_num : (0:ℝ) ≤ 4) hc₁) (norm_nonneg _)) (norm_nonneg _)
  have hR₃ : ‖R₃‖ ≤ 64*D*τ*‖b‖*‖j‖ := by
    dsimp only [R₃]
    have hE : ‖(I:ℂ)-3*(I₀:ℂ)‖ ≤ 32*D*τ := by
      have h : (I:ℂ)-3*(I₀:ℂ) = ((I-3*I₀:ℝ):ℂ) := by push_cast; ring
      rw [h,Complex.norm_real,Real.norm_eq_abs]
      exact hLoopE
    rw [norm_mul,norm_mul,norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg hc]
    norm_num only [Complex.norm_ofNat]
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (by norm_num : (0:ℝ) ≤ 2) hc₁) (norm_nonneg b)) (norm_nonneg j)
    exact (mul_le_mul h hE (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hR₄ : ‖R₄‖ ≤ (2*I₀*m)*τ*‖b‖*‖j‖ := by
    dsimp only [R₄]
    have hE : ‖(c:ℂ)-1‖ ≤ m*τ := by
      rw [show (c:ℂ)-1 = ((c-1:ℝ):ℂ) by push_cast; ring,Complex.norm_real,Real.norm_eq_abs]
      exact hcE
    rw [norm_mul,norm_mul,norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg hI₀]
    norm_num only [Complex.norm_ofNat]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hE (by positivity)) (norm_nonneg b)) (norm_nonneg j)).trans_eq (by ring)
  have hEq : 4*(c:ℂ)*a*j+M₀+M₁-2*(I₀:ℂ)*b*j = R₀+R₁+R₂+R₃+R₄ := by
    dsimp only [R₀,R₁,R₂,R₃,R₄,M,physicalMarkedMixedTreeMass,c,I]
    ring
  change ‖4*(c:ℂ)*a*j+M₀+M₁-2*(I₀:ℂ)*b*j‖ ≤ _
  rw [hEq]
  exact ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add (norm_add_le _ _) hR₂)) hR₃)) hR₄)).trans_eq (by
        change ‖R₀‖+‖R₁‖+_+_+_ = _
        dsimp only [B,R₀,R₁,M,E₀,E₁]
        ring)

end FixedMass
