import FixedMass.CovarianceCoefficient

/-! Cancellation of the mean mass in the physical covariance drift
in the complex coordinates of the heat-kernel cumulants. -/

open PAM4D

noncomputable section
namespace FixedMass

set_option maxHeartbeats 850000 in
theorem exists_physicalCovariancePrincipal_riccati_error_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {m τ : ℝ} (a b : ℂ), 0 ≤ m → 0 < τ → τ ≤ 1 / 2 →
      ‖(Real.exp (-(m*τ)) : ℂ)*
        ((8*taggedHeatI 1 τ+4*taggedHeatJ 1 τ : ℝ)*b^2+8*a*b)-(rgCoefficient : ℝ)*b^2‖ ≤
      8*‖a+(heatContractionConstant : ℝ)*b‖*‖b‖+
        (12*C*Real.exp (-(16*τ)⁻¹)+rgCoefficient*(m*τ))*‖b‖^2 := by
  obtain ⟨C,hC,h⟩ := projectedCovarianceFlowSource_error
  refine ⟨C,hC,?_⟩
  intro m τ a b hm hτ hMax
  let e := Real.exp (-(m*τ))
  let I₀ := heatContractionConstant
  let κ := rgCoefficient
  let B := 8*taggedHeatI 1 τ+4*taggedHeatJ 1 τ
  let d := e*(B-8*I₀)-κ
  let A := a+(I₀ : ℝ)*b
  have he : projectedCovarianceFlowSource m τ (-I₀) 1-κ = d := by
    unfold projectedCovarianceFlowSource
    dsimp only [d,B,e]
    ring
  have hd : |d| ≤ 12*C*Real.exp (-(16*τ)⁻¹)+κ*(m*τ) := by
    have hh := h (a := -I₀) (b := 1) hm hτ hMax
    simp only [one_pow,mul_one] at hh
    change |projectedCovarianceFlowSource m τ (-I₀) 1-κ| ≤
      12*(C*Real.exp (-(16*τ)⁻¹))+8 * |-I₀+I₀| * |1| + κ*(m*τ) at hh
    rw [he] at hh
    simpa only [one_pow,mul_one,neg_add_cancel,abs_zero,mul_zero,zero_mul,add_zero,mul_assoc] using hh
  have he₀ : 0 ≤ e := (Real.exp_pos _).le
  have he₁ : e ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hm hτ.le))
  have heq : (e : ℂ)*((B : ℂ)*b^2+8*a*b)-(κ : ℂ)*b^2 =
      (8*(e : ℂ))*A*b+(d : ℂ)*b^2 := by
    dsimp only [d,A]
    push_cast
    ring
  change ‖(e : ℂ)*((B : ℂ)*b^2+8*a*b)-(κ : ℂ)*b^2‖ ≤ _
  rw [heq]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul,norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg he₀]
    norm_num only [Complex.norm_ofNat]
    have h := mul_le_of_le_one_left (show 0 ≤ (8*‖A‖)*‖b‖ by positivity) he₁
    exact (show (8*e*‖A‖)*‖b‖ = e*((8*‖A‖)*‖b‖) by ring).le.trans h
  · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_pow]
    exact mul_le_mul_of_nonneg_right hd (sq_nonneg _)

end FixedMass
