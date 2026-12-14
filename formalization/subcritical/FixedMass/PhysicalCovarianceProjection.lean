import FixedMass.CovarianceCoefficient
import FixedMass.PhysicalHeatConnector

/-! Identification of the normalized heat coefficient in the mean
equation of v9, §4.2, using the same loop integral as the covariance. -/

open PAM4D

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem normalized_physicalHeat_at_origin (m τ : ℝ) :
    τ * (physicalResidualConnector m 0 τ 0).re = Real.exp (-(m * τ)) * taggedHeatJ 1 τ := by
  have hZero : torusProjection4 1 (0 : Coordinates 4) = 0 := by
    ext i
    simp [torusProjection4]
  have hKernel := compactTorusHeat4_projection 1 τ (0 : Coordinates 4)
  rw [hZero] at hKernel
  simp only [physicalResidualConnector, smoothingResidualTime, mul_zero, sub_zero, one_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, taggedHeatJ, hKernel]
  ring

theorem exists_normalized_physicalHeat_at_origin_error : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {m τ : ℝ}, 0 ≤ m → 0 < τ → τ ≤ 1 / 2 →
      |τ * (physicalResidualConnector m 0 τ 0).re - 2 * heatContractionConstant| ≤
        C * Real.exp (-(16 * τ)⁻¹) + 2 * heatContractionConstant * (m * τ) := by
  obtain ⟨C,hC,h⟩ := heatContractions_unitTorus_error
  refine ⟨C,hC,?_⟩
  intro m τ hm hτ hMax
  let e := Real.exp (-(m * τ))
  let J := taggedHeatJ 1 τ
  let I₀ := heatContractionConstant
  have he₀ : 0 ≤ e := (Real.exp_pos _).le
  have he₁ : e ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hm hτ.le))
  have he₂ : |e - 1| ≤ m * τ := by
    rw [abs_of_nonpos (sub_nonpos.mpr he₁)]
    linarith only [Real.add_one_le_exp (-(m * τ))]
  rw [normalized_physicalHeat_at_origin]
  change |e * J - 2 * I₀| ≤ _
  rw [show e * J - 2 * I₀ = e * (J - 2 * I₀) + (e - 1) * (2 * I₀) by ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg he₀]
    exact (mul_le_of_le_one_left (abs_nonneg _) he₁).trans (h hτ hMax).2
  · rw [abs_mul, abs_of_nonneg (mul_nonneg (by norm_num) heatContractionConstant_pos.le), mul_comm]
    exact mul_le_mul_of_nonneg_left he₂ (mul_nonneg (by norm_num) heatContractionConstant_pos.le)

end FixedMass
