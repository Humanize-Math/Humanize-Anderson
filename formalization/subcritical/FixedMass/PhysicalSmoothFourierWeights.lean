import FixedMass.PhysicalTerminalOrdinaryEnvelope
import FixedMass.DistributionProductTest

/-! The centered-mode envelope is summable against the literal
Fourier coefficients of any native smooth kernel test. -/

open Function MeasureTheory PAM4D
open scoped BigOperators ContDiff ENNReal FixedMass NNReal

noncomputable section
namespace FixedMass

local instance physicalSmoothFourierWeights_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem torusOperatorModeLipschitzConstant_le_weight (k : Grid 4) :
    (torusOperatorModeLipschitzConstant k : ℝ) ≤ 4 * unitTorusModeWeight (k,false) := by
  have h (i : Fin 4) : 2*Real.pi*|(k i : ℝ)| ≤ 1 + (periodicFrequency 1 k i)^2 := by
    rw [← abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi),← abs_mul]
    have h' : (2*Real.pi)*(k i : ℝ) = periodicFrequency 1 k i := by
      simp [periodicFrequency,gridPoint]
    rw [h']
    nlinarith only [sq_nonneg (|periodicFrequency 1 k i|-1), sq_abs (periodicFrequency 1 k i),
      abs_nonneg (periodicFrequency 1 k i)]
  change ∑ i : Fin 4, 2 * Real.pi * |(k i : ℝ)| ≤ _
  refine (Finset.sum_le_sum fun i _ ↦ h i).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  change 4*(1 : ℝ) + (∑ i : Fin 4, periodicFrequency 1 k i ^ 2) ≤ 4*(1+∑ i : Fin 4, periodicFrequency 1 k i ^ 2)
  have hS : 0 ≤ ∑ i : Fin 4, periodicFrequency 1 k i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith only [hS]

theorem torusCovarianceEndpointLipschitzConstant_conjugatePair_le_weight (k l : Grid 4) :
    (torusCovarianceEndpointLipschitzConstant ![k,-k] ![l,-l] : ℝ) ≤
      16 * unitTorusKernelWeight ((k,false),(l,false)) := by
  have hEquiv (k : Grid 4) :
      (torusOperatorModeLipschitzConstant (-k) : ℝ) = (torusOperatorModeLipschitzConstant k : ℝ) := by
    simp [torusOperatorModeLipschitzConstant,Pi.neg_apply]
  let A := unitTorusModeWeight (k,false)
  let B := unitTorusModeWeight (l,false)
  have hA : 1 ≤ A := one_le_unitTorusModeWeight _
  have hB : 1 ≤ B := one_le_unitTorusModeWeight _
  have hAp : A ≤ A*B := le_mul_of_one_le_right (zero_le_one.trans hA) hB
  have hBp : B ≤ A*B := le_mul_of_one_le_left (zero_le_one.trans hB) hA
  simp only [torusCovarianceEndpointLipschitzConstant,NNReal.coe_sum, ← Finset.univ_product_univ,
    Finset.sum_product,Fintype.sum_bool,Fin.sum_univ_two,if_true,Bool.false_eq_true,if_false,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons,NNReal.coe_add,hEquiv]
  change _ ≤ 16*(A*B)
  linarith only [torusOperatorModeLipschitzConstant_le_weight k,
    torusOperatorModeLipschitzConstant_le_weight l,hAp,hBp]

theorem unitNativeProductFourierCoefficient_weighted_norm_summable
    (F : C(UnitTorus × UnitTorus, ℂ)) (hF : ContDiff ℝ ∞ (unitProductLift F)) (d : ℕ) :
    Summable (fun p : Grid 4 × Grid 4 ↦
      ‖unitNativeProductFourierCoefficient F p.1 p.2‖ * unitTorusKernelWeight ((p.1,false),(p.2,false))^d) := by
  let e (p : Grid 4 × Grid 4) : RealTorusMode × RealTorusMode := ((p.1,false),(p.2,false))
  have he : Injective e := fun _ _ h ↦ Prod.ext
    (congrArg (fun p : RealTorusMode × RealTorusMode ↦ p.1.1) h)
    (congrArg (fun p : RealTorusMode × RealTorusMode ↦ p.2.1) h)
  have hS : Summable (fun p ↦ (unitTorusKernelWeight p^2)⁻¹^2) :=
    (ENNReal.summable_toReal unitTorusKernelWeight_inverse_sum.ne).congr
      (fun p ↦ ENNReal.toReal_ofReal (sq_nonneg _))
  obtain ⟨B,hB,hDecay⟩ := unitNativeProductFourierCoefficient_rapidBound F hF (d+4)
  refine Summable.of_norm_bounded _ ((hS.comp_injective he).mul_left B) fun p ↦ ?_
  have hW : 0 < unitTorusKernelWeight (e p) := zero_lt_one.trans_le (one_le_unitTorusKernelWeight _)
  change ‖‖unitNativeProductFourierCoefficient F p.1 p.2‖ * unitTorusKernelWeight (e p)^d‖ ≤
      B * ((unitTorusKernelWeight (e p)^2)⁻¹^2)
  rw [Real.norm_of_nonneg (by positivity),inv_pow,← pow_mul,← div_eq_mul_inv]
  refine (le_div_iff₀ (pow_pos hW _)).2 ?_
  rw [mul_assoc, ← pow_add, mul_comm]
  exact hDecay p.1 p.2

theorem unitNativeProductFourierCoefficient_conjugateEnvelope_summable
    (F : C(UnitTorus × UnitTorus, ℂ)) (hF : ContDiff ℝ ∞ (unitProductLift F)) (v : ℂ) :
    Summable (fun p : Grid 4 × Grid 4 ↦
      ‖unitNativeProductFourierCoefficient F p.1 p.2‖ *
        ((1+Real.exp 2*(‖v‖+1+(torusCovarianceEndpointLipschitzConstant
          ![p.1,-p.1] ![p.2,-p.2] : ℝ)))/2)) := by
  let A := (1+Real.exp 2*(‖v‖+1+16))/2
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  refine Summable.of_norm_bounded _ ((unitNativeProductFourierCoefficient_weighted_norm_summable F hF 1).mul_right A)
    fun p ↦ ?_
  let W := unitTorusKernelWeight ((p.1,false),(p.2,false))
  have hW : 1 ≤ W := one_le_unitTorusKernelWeight _
  have hD := torusCovarianceEndpointLipschitzConstant_conjugatePair_le_weight p.1 p.2
  rw [Real.norm_of_nonneg (by positivity),pow_one, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  dsimp only [A]
  have hE := mul_le_mul_of_nonneg_left hW (show 0 ≤ Real.exp 2 * (‖v‖+1)+1 by positivity)
  have hD' := mul_le_mul_of_nonneg_left hD (Real.exp_nonneg 2)
  change (1+Real.exp 2*(‖v‖+1+(torusCovarianceEndpointLipschitzConstant ![p.1,-p.1] ![p.2,-p.2] : ℝ)))/2 ≤
    W*((1+Real.exp 2*(‖v‖+1+16))/2)
  nlinarith only [hE,hD']

end FixedMass
