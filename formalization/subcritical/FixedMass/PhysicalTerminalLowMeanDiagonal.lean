import FixedMass.PhysicalTerminalLowModeExpansion

/-! The mean of the low-source quadratic form uses only diagonal modes
when the Fourier coefficient means are stationary. -/

open Function MeasureTheory PAM4D
open scoped BigOperators ComplexConjugate ENNReal FixedMass InnerProductSpace

noncomputable section
namespace FixedMass

local instance physicalTerminalLowMeanDiagonal_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {Ω : Type*} [MeasurableSpace Ω]

set_option maxHeartbeats 850000 in
theorem integral_terminal_low_source_eq_diagonal_sum
    (μ : Measure Ω) {m τ : ℝ} (hm : 0 < m) (hτ : 0 < τ) (V : Ω → UnitTorusOperator)
    (g : ℝ) (F : UnitTorusL2)
    (hI : ∀ k l, Integrable (fun p ↦ (g : ℂ)⁻¹ * torusOperatorKernelCoeff (V p) k l) μ)
    (hOff : ∀ k l, l ≠ k → (∫ p, (g : ℂ)⁻¹ * torusOperatorKernelCoeff (V p) k l ∂μ) = 0) :
    let c (k : Grid 4) := (torusOperatorFourierBasis 1).repr (bareGreen m hm F) k
    let U := bareGreen m hm (terminalLowProjection τ F)
    (∫ p, (g : ℂ)⁻¹ * ⟪U,V p U⟫_ℂ ∂μ) =
      ∑ k ∈ terminalLowModes hτ,
        (conj (c k)*c k)*(∫ p, (g : ℂ)⁻¹ * torusOperatorKernelCoeff (V p) k k ∂μ) := by
  intro c U
  let T := terminalLowModes hτ
  let X (k l : Grid 4) (p : Ω) := (g : ℂ)⁻¹ * torusOperatorKernelCoeff (V p) k l
  let Y (k l : Grid 4) (p : Ω) := (conj (c k)*c l) * X k l p
  have hK (p : Ω) : (g : ℂ)⁻¹ * ⟪U,V p U⟫_ℂ = ∑ k ∈ T, ∑ l ∈ T, Y k l p := by
    dsimp only [U]
    rw [terminal_low_source_kernel_pair_eq_sum hm hτ (V p) F]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    dsimp only [Y,X,c]
    ring
  have hY (k l : Grid 4) : Integrable (Y k l) μ := (hI k l).const_mul _
  change _ = ∑ k ∈ T, (conj (c k)*c k)*∫ p, X k k p ∂μ
  calc
    _ = ∫ p, ∑ k ∈ T, ∑ l ∈ T, Y k l p ∂μ := integral_congr_ae (ae_of_all _ hK)
    _ = ∑ k ∈ T, ∫ p, ∑ l ∈ T, Y k l p ∂μ :=
      integral_finset_sum _ fun k _ ↦ integrable_finset_sum _ fun l _ ↦ hY k l
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [integral_finset_sum _ (fun l _ ↦ hY k l)]
      have hYI (l : Grid 4) : (∫ p, Y k l p ∂μ) = (conj (c k)*c l)*∫ p, X k l p ∂μ :=
        integral_const_mul _ _
      simp_rw [hYI]
      apply Finset.sum_eq_single_of_mem k hk
      intro l _ hl
      rw [show (∫ p, X k l p ∂μ) = 0 from hOff k l hl,mul_zero]

end FixedMass
