import FixedMass.PhysicalTerminalMovingCovarianceWeights
import FixedMass.PhysicalTerminalMovingCovarianceSum
import FixedMass.PhysicalTerminalMovingModeCumulants

/-! A polynomial covariance envelope remains summable after the signed
real Fourier expansion and insertion of the deterministic test weights. -/

open Function MeasureTheory PAM4D
open scoped BigOperators FixedMass Topology

namespace FixedMass
noncomputable section

local instance physicalTerminalMovingCovarianceDominated_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem physicalFourierSignArray_weight {J : Type*}
    (tests : J → PhysicalFourierComponent) (a : Fin 2 → J) (b : Fin 2 → Fin 2) (i : Fin 2) :
    unitTorusKernelWeight (((physicalFourierSignArray tests a b i).1,false),((physicalFourierSignArray tests a b i).2,false)) =
      physicalFourierComponentWeight (tests (a i)) := by
  have hW (k : Grid 4) (s : Fin 2) : unitTorusModeWeight (modeComponentSign k s,false) = unitTorusModeWeight (k,false) := by
    change 1 + squareSum (periodicFrequency 1 (modeComponentSign k s)) = 1 + squareSum (periodicFrequency 1 k)
    rw [squareSum_periodicFrequency_modeComponentSign]
  simp only [physicalFourierSignArray,physicalFourierComponentWeight,unitTorusKernelWeight,hW]

private theorem norm_physicalFourierSignWeight_le {J : Type*}
    (tests : J → PhysicalFourierComponent) (w : J → ℝ) (a : Fin 2 → J) (b : Fin 2 → Fin 2) :
    ‖physicalFourierSignWeight tests w a b‖ ≤ |w (a 0)| * |w (a 1)| := by
  simp only [physicalFourierSignWeight,norm_mul,norm_prod,Fin.prod_univ_two,Complex.norm_real,Real.norm_eq_abs]
  have h := mul_le_mul (norm_modeComponentCoeff_le_one (tests (a 0)).isImag (b 0))
    (norm_modeComponentCoeff_le_one (tests (a 1)).isImag (b 1)) (norm_nonneg _) zero_le_one
  exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (h.trans_eq (one_mul _))

set_option maxHeartbeats 1300000 in
theorem norm_physicalFourierCovarianceSummand_le_of_uniform {J : Type*}
    (tests : J → PhysicalFourierComponent) (w : J → ℝ)
    (C : (Fin 2 → J) → (Fin 2 → Fin 2) → ℂ) (C₀ : (Fin 2 → Fin 2) → ℂ)
    {K : ℝ} (hK : 0 ≤ K) (z : (J × J) × (Fin 2 → Fin 2)) :
    let a : Fin 2 → J := ![z.1.1,z.1.2]
    let k (i : Fin 2) := (physicalFourierSignArray tests a z.2 i).1
    let l (i : Fin 2) := (physicalFourierSignArray tests a z.2 i).2
    let D₀ := (∑ a : Fin 2 → Fin 2, ‖C₀ a‖) + 1 + (torusCovarianceEndpointLipschitzConstant 0 0 : ℝ)
    let B (j : J) := |w j| * physicalFourierComponentWeight (tests j)
    ‖C a z.2‖ ≤ K*(‖C₀ (fun i ↦ (tests (a i)).species)‖+1+
      (torusCovarianceEndpointLipschitzConstant 0 0 : ℝ)+(torusCovarianceEndpointLipschitzConstant k l : ℝ)) →
    ‖physicalFourierCovarianceSummand tests w C z‖ ≤ (K*(D₀+16))*(B z.1.1*B z.1.2) := by
  intro a k l D₀ B hC
  let Wt (j : J) := physicalFourierComponentWeight (tests j)
  have hWt (j : J) := one_le_physicalFourierComponentWeight (tests j)
  have hD₀ : 0 ≤ D₀ := by unfold D₀; positivity
  have hLip := torusCovarianceEndpointLipschitzConstant_le_product_weight k l
  change _ ≤ 16 * unitTorusKernelWeight (((physicalFourierSignArray tests a z.2 0).1,false),
    ((physicalFourierSignArray tests a z.2 0).2,false)) * unitTorusKernelWeight
    (((physicalFourierSignArray tests a z.2 1).1,false),((physicalFourierSignArray tests a z.2 1).2,false)) at hLip
  rw [physicalFourierSignArray_weight,physicalFourierSignArray_weight] at hLip
  have hCMass : ‖C₀ (fun i ↦ (tests (a i)).species)‖ ≤ ∑ s : Fin 2 → Fin 2, ‖C₀ s‖ :=
    Finset.single_le_sum (f := fun s : Fin 2 → Fin 2 ↦ ‖C₀ s‖) (fun _ _ ↦ norm_nonneg _)
      (Finset.mem_univ (fun i ↦ (tests (a i)).species))
  have hFactor : ‖C₀ (fun i ↦ (tests (a i)).species)‖+1+(torusCovarianceEndpointLipschitzConstant 0 0 : ℝ) ≤
      D₀*(Wt (a 0)*Wt (a 1)) := by
    calc
      _ ≤ D₀ := add_le_add_right (add_le_add_right hCMass 1) _
      _ ≤ _ := le_mul_of_one_le_right hD₀ (one_le_mul_of_one_le_of_one_le (hWt _) (hWt _))
  have hC' := hC.trans (mul_le_mul_of_nonneg_left (add_le_add hFactor hLip) hK)
  have hS := norm_physicalFourierSignWeight_le tests w a z.2
  unfold physicalFourierCovarianceSummand
  rw [norm_mul]
  refine (mul_le_mul hS hC' (norm_nonneg _) (mul_nonneg (abs_nonneg _) (abs_nonneg _))).trans_eq ?_
  change |w (a 0)| * |w (a 1)| * _ = (K*(D₀+16))*(B (a 0)*B (a 1))
  dsimp only [B,Wt]
  ring

end
end FixedMass
