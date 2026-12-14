import FixedMass.Flow
import PAM4D.HeatOrigin

/-! The two physical heat contractions and the cancellation of the
diagonal mass in v9, §4.3. -/

open PAM4D

noncomputable section
namespace FixedMass

def heatContractionConstant : ℝ := (16 * Real.pi ^ 2)⁻¹

theorem heatContractionConstant_pos : 0 < heatContractionConstant := by
  unfold heatContractionConstant
  positivity

theorem rgCoefficient_eq_heatContraction : rgCoefficient = 8 * heatContractionConstant := by
  unfold rgCoefficient heatContractionConstant
  field_simp [Real.pi_ne_zero]
  ring

theorem heatContractions_unitTorus_error :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {τ : ℝ}, 0 < τ → τ ≤ 1 / 2 →
      |taggedHeatI 1 τ - heatContractionConstant| ≤ C * Real.exp (-(16 * τ)⁻¹) ∧
      |taggedHeatJ 1 τ - 2 * heatContractionConstant| ≤ C * Real.exp (-(16 * τ)⁻¹) := by
  obtain ⟨C, hC, h⟩ := taggedHeatIJ_error
  refine ⟨C, hC, fun hτ hMax ↦ ?_⟩
  have h₂ : (8 * Real.pi ^ 2)⁻¹ = 2 * heatContractionConstant := by
    unfold heatContractionConstant
    field_simp [Real.pi_ne_zero]
    ring
  have h₃ : ∀ τ : ℝ, -(1 : ℝ) ^ 2 / (16 * τ) = -(16 * τ)⁻¹ := by
    intro τ
    simp [div_eq_mul_inv]
  obtain ⟨hI, hJ⟩ := h (L := 1) le_rfl hτ hMax
  exact ⟨by simpa only [h₃, heatContractionConstant] using hI,
    by simpa only [h₃, h₂] using hJ⟩

/-- Diagonal contribution of the six tree terms in each of the two
rooted covariance insertions and of the two singleton positions. -/
def projectedCovarianceFlowSource (m τ a b : ℝ) : ℝ :=
  2 * Real.exp (-(m * τ)) * ((4 * taggedHeatI 1 τ + 2 * taggedHeatJ 1 τ) * b ^ 2 + 4 * a * b)

theorem projectedCovarianceFlowSource_decomposition (m τ a b : ℝ) :
    let e := Real.exp (-(m * τ))
    let I₀ := heatContractionConstant
    let I := taggedHeatI 1 τ
    let J := taggedHeatJ 1 τ
    projectedCovarianceFlowSource m τ a b - rgCoefficient * b ^ 2 =
      e * ((2 * (4 * (I - I₀) + 2 * (J - 2 * I₀))) * b ^ 2 + 8 * (a + I₀ * b) * b) +
        (e - 1) * (rgCoefficient * b ^ 2) := by
  dsimp only [projectedCovarianceFlowSource]
  rw [rgCoefficient_eq_heatContraction]
  ring

theorem projectedCovarianceFlowSource_error :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {m τ a b : ℝ}, 0 ≤ m → 0 < τ → τ ≤ 1 / 2 →
      |projectedCovarianceFlowSource m τ a b - rgCoefficient * b ^ 2| ≤
        12 * (C * Real.exp (-(16 * τ)⁻¹)) * b ^ 2 +
          8 * |a + heatContractionConstant * b| * |b| +
          rgCoefficient * b ^ 2 * (m * τ) := by
  obtain ⟨C, hC, hHeat⟩ := heatContractions_unitTorus_error
  refine ⟨C, hC, ?_⟩
  intro m τ a b hm hτ hτ₁
  let e := Real.exp (-(m * τ))
  let I₀ := heatContractionConstant
  let I := taggedHeatI 1 τ
  let J := taggedHeatJ 1 τ
  let E := C * Real.exp (-(16 * τ)⁻¹)
  have he₀ : 0 ≤ e := (Real.exp_pos _).le
  have he₁ : e ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hm hτ.le))
  have he₂ : |e - 1| ≤ m * τ := by
    rw [abs_of_nonpos (sub_nonpos.mpr he₁)]
    have h : -(m * τ) + 1 ≤ e := Real.add_one_le_exp (-(m * τ))
    linarith only [h]
  have hLoop : |4 * (I - I₀) + 2 * (J - 2 * I₀)| ≤ 6 * E := by
    have hI : |I - I₀| ≤ E := (hHeat hτ hτ₁).1
    have hJ : |J - 2 * I₀| ≤ E := (hHeat hτ hτ₁).2
    calc
      _ ≤ |4 * (I - I₀)| + |2 * (J - 2 * I₀)| := abs_add_le _ _
      _ = 4 * |I - I₀| + 2 * |J - 2 * I₀| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4),
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      _ ≤ _ := by linarith only [hI, hJ]
  have hEq := projectedCovarianceFlowSource_decomposition m τ a b
  change projectedCovarianceFlowSource m τ a b - rgCoefficient * b ^ 2 =
    e * ((2 * (4 * (I - I₀) + 2 * (J - 2 * I₀))) * b ^ 2 + 8 * (a + I₀ * b) * b) +
      (e - 1) * (rgCoefficient * b ^ 2) at hEq
  rw [hEq]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg he₀]
    refine (mul_le_of_le_one_left (abs_nonneg _) he₁).trans ((abs_add_le _ _).trans ?_)
    simp only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg (sq_nonneg b),
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 8)]
    change 2 * |4 * (I - I₀) + 2 * (J - 2 * I₀)| * b ^ 2 + 8 * |a + I₀ * b| * |b| ≤
      12 * E * b ^ 2 + 8 * |a + I₀ * b| * |b|
    have h := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hLoop (by norm_num : (0 : ℝ) ≤ 2)) (sq_nonneg b)
    linarith only [h]
  · have hNonneg : 0 ≤ rgCoefficient * b ^ 2 := by unfold rgCoefficient; positivity
    rw [abs_mul, abs_of_nonneg hNonneg, mul_comm (rgCoefficient * b ^ 2)]
    exact mul_le_mul_of_nonneg_right he₂ hNonneg

end FixedMass
