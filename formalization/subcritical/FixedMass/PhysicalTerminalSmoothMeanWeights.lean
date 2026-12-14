import FixedMass.PhysicalTerminalLowModeExpansion

/-! The Green multipliers control the frequency weight in diagonal means
uniformly over all finite sharp cutoffs. -/

open Function MeasureTheory PAM4D
open scoped BigOperators ENNReal FixedMass

noncomputable section
namespace FixedMass

local instance physicalTerminalSmoothMeanWeights_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem sum_green_source_diagonalModeWeight_le {m : ℝ} (hm : 0 < m)
    (F : UnitTorusL2) (s : Finset (Grid 4)) :
    let c (k : Grid 4) := (torusOperatorFourierBasis 1).repr (bareGreen m hm F) k
    ∑ k ∈ s, (‖c k‖^2 * ((torusOperatorModeLipschitzConstant k : ℝ)^2/2)) ≤
      8*(max 1 m⁻¹)^2*‖F‖^2 := by
  intro c
  let e := torusOperatorFourierBasis 1
  let M := max 1 m⁻¹
  have hM : 1 ≤ M := le_max_left _ _
  have hMm : 1 ≤ M*m := by
    rw [← inv_mul_cancel₀ hm.ne']
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hm.le
  have hCoeff (k : Grid 4) :
      ‖c k‖^2 * ((torusOperatorModeLipschitzConstant k : ℝ)^2/2) ≤
        (8*M^2)*‖e.repr F k‖^2 := by
    let f := squareSum (periodicFrequency 1 k)
    have hf : 0 ≤ f := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hW : unitTorusModeWeight (k,false) ≤ M*(m+f) := by
      change 1+f ≤ M*(m+f)
      rw [mul_add]
      exact add_le_add hMm (le_mul_of_one_le_left hf hM)
    have hBound : (torusOperatorModeLipschitzConstant k : ℝ) ≤ (4*M)*massiveFrequency m k := by
      refine (torusOperatorModeLipschitzConstant_le_weight k).trans ?_
      have h := mul_le_mul_of_nonneg_left hW (by norm_num : (0 : ℝ) ≤ 4)
      simpa only [massiveFrequency, f, mul_assoc] using h
    have hGreen : c k = ((massiveFrequency m k : ℝ) : ℂ)⁻¹ * e.repr F k := by
      simp only [c,e,bareGreen,torusFreeResolvent_repr,torusFreeResolventSymbol,massiveFrequency,
        Complex.ofReal_add]
    have hPos := massiveFrequency_pos hm k
    have hEnergy : ‖c k‖ * (torusOperatorModeLipschitzConstant k : ℝ) ≤ (4*M)*‖e.repr F k‖ := by
      rw [hGreen,norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hPos.le]
      refine (mul_le_mul_of_nonneg_left hBound (by positivity)).trans_eq ?_
      field_simp [hPos.ne'] <;> ring
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ ‖c k‖ * (torusOperatorModeLipschitzConstant k : ℝ))
      hEnergy 2
    rw [mul_pow,mul_pow] at h
    nlinarith only [h]
  calc
    _ ≤ ∑ k ∈ s, (8*M^2)*‖e.repr F k‖^2 := Finset.sum_le_sum fun k _ ↦ hCoeff k
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h := lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) (e.repr F) s
      simpa only [ENNReal.toReal_ofNat,Real.rpow_two,LinearIsometryEquiv.norm_map] using h

end FixedMass
