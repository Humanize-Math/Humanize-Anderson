import FixedMass.PhysicalTerminalLowModeExpansion
import FixedMass.EffectiveFlow

/-! The screened gap controls the Green-tested effective operator before
any local rough estimate. This gives fixed-order moment envelopes. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators FixedMass InnerProductSpace Topology

namespace FixedMass
noncomputable section

local instance physicalTerminalGapTestMoment_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem cutoffGreen_apply_compensated_source {m τ : ℝ} (hm : 0 < m) (hτ : 0 < τ) (f : UnitTorusL2) :
    cutoffGreen m τ hm hτ (f+freeCorrection m τ hm hτ (bareGreen m hm f)) = bareGreen m hm f := by
  rw [map_add,← ContinuousLinearMap.comp_apply,cutoffGreen_comp_correction hm hτ]
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [map_add,lp.coeFn_add,Pi.add_apply,cutoffGreen_repr hm hτ,massiveHeat_repr hτ]
  change ((cutoffGreenSymbol τ (massiveFrequency m k) : ℝ) : ℂ) * (torusOperatorFourierBasis 1).repr f k +
      ((freeHeatSymbol τ (massiveFrequency m k) : ℝ) : ℂ) *
        (torusOperatorFourierBasis 1).repr (bareGreen m hm f) k = _
  simp only [bareGreen,torusFreeResolvent_repr,torusFreeResolventSymbol,massiveFrequency,Complex.ofReal_add]
  have h : ((cutoffGreenSymbol τ (massiveFrequency m k) : ℝ) : ℂ) =
      (1-((freeHeatSymbol τ (massiveFrequency m k) : ℝ) : ℂ))*((massiveFrequency m k : ℝ) : ℂ)⁻¹ := by
    simp [cutoffGreenSymbol,div_eq_mul_inv]
  simp only [massiveFrequency,Complex.ofReal_add] at h
  rw [h]
  ring

set_option maxHeartbeats 1300000 in
theorem norm_effectivePotential_greenPairing_le_of_screeningGap {m τ δ : ℝ} (hm : 0 < m) (hτ : 0 < τ)
    (hτ₁ : τ ≤ 1) (hδ : 0 < δ) (U : UnitTorusOperator)
    (hSym : ∀ u v, ⟪U u,v⟫_ℂ = ⟪u,U v⟫_ℂ)
    (hGap : ∀ f : UnitTorusDomain,
      (δ/τ)*‖(f : UnitTorusL2)‖^2 ≤ (⟪(f : UnitTorusL2),screenedOperator m τ hm hτ U f⟫_ℂ).re)
    (f : UnitTorusL2) :
    let b := bareGreen m hm f
    ‖⟪b,effectivePotential (cutoffGreen m τ hm hτ) U b⟫_ℂ‖ ≤
      ((1+δ⁻¹)*(1+m⁻¹)^2)*τ⁻¹*‖f‖^2 := by
  intro b
  let K := cutoffGreen m τ hm hτ
  let R := screenedInverse m τ hm hτ U
  let V := effectivePotential K U
  let z := f+freeCorrection m τ hm hτ b
  have hz : K z = b := cutoffGreen_apply_compensated_source hm hτ f
  have hR : ‖R‖ ≤ (δ/τ)⁻¹ := (screenedInverse_of_positive_gap hm hτ (div_pos hδ hτ) U hSym hGap).2
  have hInv := screenedFactor_isUnit_of_positive_gap hm hτ (div_pos hδ hτ) U hSym hGap
  have hK : ‖K‖ ≤ τ := cutoffGreen_norm_le hm hτ
  have hPair : ⟪b,V b⟫_ℂ = ⟪z,(R-K) z⟫_ℂ := by
    change ⟪b,V b⟫_ℂ = ⟪z,(screenedInverse m τ hm hτ U-K) z⟫_ℂ
    rw [screenedInverse_eq_cutoff_add_effective hm hτ hInv]
    change ⟪b,V b⟫_ℂ = ⟪z,(K+K*V*K-K) z⟫_ℂ
    rw [add_sub_cancel_left,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply]
    rw [← cutoffGreen_inner_symmetric hm hτ,hz]
  have h₀ : ‖b‖ ≤ m⁻¹*‖f‖ := (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (bareGreen_norm_le m hm) (norm_nonneg _))
  have hZ : ‖z‖ ≤ (1+m⁻¹)*τ⁻¹*‖f‖ := by
    have h₁ : ‖freeCorrection m τ hm hτ b‖ ≤ τ⁻¹*(m⁻¹*‖f‖) := by
      calc
        _ ≤ ‖freeCorrection m τ hm hτ‖*‖b‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ _ := mul_le_mul (freeCorrection_norm_le hm hτ) h₀ (norm_nonneg _) (inv_nonneg.mpr hτ.le)
    have hτ' : 1 ≤ τ⁻¹ := (one_le_inv₀ hτ).mpr hτ₁
    calc
      _ ≤ ‖f‖+‖freeCorrection m τ hm hτ b‖ := norm_add_le _ _
      _ ≤ τ⁻¹*‖f‖+τ⁻¹*(m⁻¹*‖f‖) := add_le_add (le_mul_of_one_le_left (norm_nonneg _) hτ') h₁
      _ = _ := by ring
  have hRK : ‖R-K‖ ≤ (1+δ⁻¹)*τ := by
    apply (norm_sub_le _ _).trans
    refine (add_le_add hR hK).trans_eq ?_
    rw [inv_div,div_eq_mul_inv]
    ring
  rw [hPair]
  calc
    _ ≤ ‖z‖*(‖R-K‖*‖z‖) := (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
    _ ≤ ((1+m⁻¹)*τ⁻¹*‖f‖)*(((1+δ⁻¹)*τ)*((1+m⁻¹)*τ⁻¹*‖f‖)) := by gcongr
    _ = _ := by field_simp [hτ.ne']; ring

set_option maxHeartbeats 1500000 in
theorem eventually_physical_terminal_normalized_low_pairing_ae_bound
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m δ strength Bclamp : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hstrength : 0 < strength) (hBclamp : 0 ≤ Bclamp)
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (n : ℝ → ℕ) (q : ∀ ε, Fin (n ε) → ScreeningRadius) (counterterm : ℝ → ℝ)
    (hGap : ∀ᶠ ε in cutoffFilter,
      let μ := physicalScreeningProductLaw P (logCutoff ε) (q ε)
      let U := physicalScreeningOnProduct m hm
        (clampedScreeningInitial hBclamp strength ε (counterterm ε) (φ.sample W ε) (φ.measurable_sample W ε)) (q ε)
      ∀ᵐ p ∂μ, physicalScreeningGapAt m hm (terminalPhysicalRadius_pos ε) δ (U.operator p)) :
    ∀ᶠ ε in cutoffFilter,
      let r := terminalPhysicalRadius ε
      let hr := terminalPhysicalRadius_pos ε
      let μ := physicalScreeningProductLaw P (logCutoff ε) (q ε)
      let U := physicalScreeningOnProduct m hm
        (clampedScreeningInitial hBclamp strength ε (counterterm ε) (φ.sample W ε) (φ.measurable_sample W ε)) (q ε)
      ∀ᵐ p ∂μ, ∀ f : UnitTorusL2,
        let u := bareGreen m hm (terminalLowProjection (r^2) f)
        |(((coupling strength ε : ℂ)⁻¹)*⟪u,effectivePotential (cutoffGreen m (r^2) hm (pow_pos hr 2)) (U.operator p) u⟫_ℂ).re| ≤
          (((1+δ⁻¹)*(1+m⁻¹)^2)*strength⁻¹*‖f‖^2)*logCutoff ε := by
  filter_upwards [hGap,terminalLogScale_eventually_eq,tendsto_logCutoff_atTop.eventually_ge_atTop 1]
    with ε hGap' hLog hL
  intro r hr μ U
  let L := logCutoff ε
  let g := coupling strength ε
  let C := (1+δ⁻¹)*(1+m⁻¹)^2
  have hC : 0 ≤ C := by unfold C; positivity
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hg : 0 < g := div_pos hstrength (Real.sqrt_pos.mpr hL₀)
  have hR : (r^2)⁻¹ = L^(1/8 : ℝ) := by
    change (finalRadius (terminalLogScale ε)^2)⁻¹ = _
    rw [hLog,finalRadius,← Real.rpow_mul_natCast hL₀.le,← Real.rpow_neg hL₀.le]
    congr 1
    norm_num
  have hgInv : g⁻¹ = strength⁻¹*L^(1/2 : ℝ) := by
    change (strength/Real.sqrt L)⁻¹ = _
    rw [inv_div,div_eq_mul_inv,Real.sqrt_eq_rpow,mul_comm]
  have hRate : g⁻¹*(r^2)⁻¹ ≤ strength⁻¹*L := by
    rw [hgInv,hR,mul_assoc,← Real.rpow_add hL₀]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hstrength.le)
    calc
      _ ≤ L^(1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
      _ = _ := Real.rpow_one _
  filter_upwards [hGap'] with p hp
  intro f u
  let f' := terminalLowProjection (r^2) f
  have hFn : ‖f'‖ ≤ ‖f‖ := (ContinuousLinearMap.le_opNorm _ _).trans
    ((mul_le_mul_of_nonneg_right (terminalLowProjection_norm_le (r^2)) (norm_nonneg _)).trans_eq (one_mul _))
  have hτ₁ : r^2 ≤ 1 := pow_le_one₀ hr.le (terminalPhysicalRadius_le_one ε)
  let V := effectivePotential (cutoffGreen m (r^2) hm (pow_pos hr 2)) (U.operator p)
  have hPair : ‖⟪u,V u⟫_ℂ‖ ≤ C*(r^2)⁻¹*‖f'‖^2 :=
    norm_effectivePotential_greenPairing_le_of_screeningGap hm (pow_pos hr 2) hτ₁ hδ
      (U.operator p) (U.operator_inner_symmetric p) hp f'
  calc
    _ ≤ ‖(g : ℂ)⁻¹ * ⟪u,V u⟫_ℂ‖ := Complex.abs_re_le_norm _
    _ ≤ g⁻¹*(C*(r^2)⁻¹*‖f'‖^2) := by
      rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hg.le]
      exact mul_le_mul_of_nonneg_left hPair (inv_nonneg.mpr hg.le)
    _ ≤ g⁻¹*(C*(r^2)⁻¹*‖f‖^2) := by gcongr
    _ = (C*‖f‖^2)*(g⁻¹*(r^2)⁻¹) := by ring
    _ ≤ (C*‖f‖^2)*(strength⁻¹*L) := mul_le_mul_of_nonneg_left hRate (by positivity)
    _ = _ := by unfold C; ring

end
end FixedMass
