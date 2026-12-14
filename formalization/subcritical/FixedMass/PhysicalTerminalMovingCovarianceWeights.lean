import FixedMass.PhysicalTerminalLowModeExpansion
import FixedMass.PhysicalTerminalFiniteModeTests

/-! Polynomial bounds for the deterministic Fourier weights that occur
when a terminal covariance is tested against smooth sources. -/

open Function MeasureTheory PAM4D
open scoped BigOperators ComplexConjugate ContDiff ENNReal FixedMass NNReal

namespace FixedMass
noncomputable section

local instance physicalTerminalMovingCovarianceWeights_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def physicalFourierComponentWeight (a : PhysicalFourierComponent) : ℝ :=
  unitTorusKernelWeight ((a.leftMode,false),(a.rightMode,false))

theorem one_le_physicalFourierComponentWeight (a : PhysicalFourierComponent) : 1 ≤ physicalFourierComponentWeight a :=
  one_le_unitTorusKernelWeight _

theorem torusCovarianceEndpointLipschitzConstant_le_product_weight (k l : Fin 2 → Grid 4) :
    (torusCovarianceEndpointLipschitzConstant k l : ℝ) ≤
      16*unitTorusKernelWeight ((k 0,false),(l 0,false))*unitTorusKernelWeight ((k 1,false),(l 1,false)) := by
  let w (a : Grid 4) := unitTorusModeWeight (a,false)
  let B := (w (k 0)*w (l 0))*(w (k 1)*w (l 1))
  have hw (a : Grid 4) : 1 ≤ w a := one_le_unitTorusModeWeight _
  have hB (i : Fin 2) : w (k i)*w (l i) ≤ B := by
    fin_cases i
    · exact le_mul_of_one_le_right (mul_nonneg (zero_le_one.trans (hw _)) (zero_le_one.trans (hw _)))
        (one_le_mul_of_one_le_of_one_le (hw _) (hw _))
    · exact le_mul_of_one_le_left (mul_nonneg (zero_le_one.trans (hw _)) (zero_le_one.trans (hw _)))
        (one_le_mul_of_one_le_of_one_le (hw _) (hw _))
  have hk (i : Fin 2) : (torusOperatorModeLipschitzConstant (k i) : ℝ) ≤ 4*B :=
    (torusOperatorModeLipschitzConstant_le_weight (k i)).trans
      (mul_le_mul_of_nonneg_left ((le_mul_of_one_le_right (zero_le_one.trans (hw _)) (hw _)).trans (hB i)) (by norm_num))
  have hl (i : Fin 2) : (torusOperatorModeLipschitzConstant (l i) : ℝ) ≤ 4*B :=
    (torusOperatorModeLipschitzConstant_le_weight (l i)).trans
      (mul_le_mul_of_nonneg_left ((le_mul_of_one_le_left (zero_le_one.trans (hw _)) (hw _)).trans (hB i)) (by norm_num))
  change _ ≤ 16*(w (k 0)*w (l 0))*(w (k 1)*w (l 1))
  simp only [torusCovarianceEndpointLipschitzConstant,NNReal.coe_sum,← Finset.univ_product_univ,
    Finset.sum_product,Fintype.sum_bool,Fin.sum_univ_two,if_true,Bool.false_eq_true,if_false,NNReal.coe_add]
  have h₀ := hk 0
  have h₁ := hk 1
  have h₂ := hl 0
  have h₃ := hl 1
  unfold B at h₀ h₁ h₂ h₃
  nlinarith only [h₀,h₁,h₂,h₃]

theorem summable_native_green_modePair_weighted {m : ℝ} (hm : 0 < m) (F : C(UnitTorus, ℂ))
    (hF : ContDiff ℝ ∞ (fun x : Coordinates 4 ↦ F (torusProjection4 1 x))) (d : ℕ) :
    let c (k : Grid 4) := (torusOperatorFourierBasis 1).repr (bareGreen m hm (torusInitialDataL2 F)) k
    Summable (fun p : Grid 4 × Grid 4 ↦ ‖conj (c p.1)*c p.2‖ *
      unitTorusKernelWeight ((p.1,false),(p.2,false))^d) := by
  intro c
  let e (p : Grid 4 × Grid 4) : RealTorusMode × RealTorusMode := ((p.1,false),(p.2,false))
  have he : Injective e := fun _ _ h ↦ Prod.ext
    (congrArg (fun p : RealTorusMode × RealTorusMode ↦ p.1.1) h)
    (congrArg (fun p : RealTorusMode × RealTorusMode ↦ p.2.1) h)
  have hS : Summable (fun p ↦ (unitTorusKernelWeight p^2)⁻¹^2) :=
    (ENNReal.summable_toReal unitTorusKernelWeight_inverse_sum.ne).congr
      (fun p ↦ ENNReal.toReal_ofReal (sq_nonneg _))
  obtain ⟨B,hB,hDecay⟩ := unitNativeFourierCoefficient_rapidBound F hF (d+4)
  let D := m⁻¹*B
  have hD : 0 ≤ D := mul_nonneg (inv_nonneg.mpr hm.le) hB
  have hC (k : Grid 4) : unitTorusModeWeight (k,false)^(d+4) * ‖c k‖ ≤ D := by
    have hGreen : c k = ((massiveFrequency m k : ℝ) : ℂ)⁻¹ * unitNativeFourierCoefficient F k := by
      simp only [c,bareGreen,torusFreeResolvent_repr,torusFreeResolventSymbol,massiveFrequency,
        Complex.ofReal_add,unitNativeFourierCoefficient_eq_repr]
    rw [hGreen,norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (massiveFrequency_pos hm k).le,mul_left_comm]
    exact mul_le_mul (inv_anti₀ hm (massiveFrequency_ge m k)) (hDecay k)
      (mul_nonneg (pow_nonneg (zero_le_one.trans (one_le_unitTorusModeWeight _)) _) (norm_nonneg _))
      (inv_nonneg.mpr hm.le)
  refine Summable.of_norm_bounded _ ((hS.comp_injective he).mul_left (D^2)) fun p ↦ ?_
  let W := unitTorusKernelWeight (e p)
  have hW : 0 < W := zero_lt_one.trans_le (one_le_unitTorusKernelWeight _)
  change ‖‖conj (c p.1)*c p.2‖*W^d‖ ≤ D^2*((W^2)⁻¹^2)
  rw [Real.norm_of_nonneg (by positivity), norm_mul, Complex.norm_conj, inv_pow, ← pow_mul, ← div_eq_mul_inv]
  refine (le_div_iff₀ (pow_pos hW _)).2 ?_
  calc
    _ = (unitTorusModeWeight (p.1,false)^(d+4)*‖c p.1‖) *
        (unitTorusModeWeight (p.2,false)^(d+4)*‖c p.2‖) := by
      norm_num only [W,e,unitTorusKernelWeight,mul_pow,← pow_add]
      rw [pow_add,pow_add]
      ring
    _ ≤ _ := by
      rw [pow_two]
      exact mul_le_mul (hC p.1) (hC p.2)
        (mul_nonneg (pow_nonneg (zero_le_one.trans (one_le_unitTorusModeWeight _)) _) (norm_nonneg _)) hD

end
end FixedMass
