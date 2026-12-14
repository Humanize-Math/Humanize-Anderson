import FixedMass.PhysicalTerminalCanonicalMean
import FixedMass.PhysicalPointMeanResmooth
import FixedMass.PhysicalTerminalCovarianceClockReadout
import FixedMass.PhysicalTerminalScheduleGap
import FixedMass.PhysicalArityMeanBand

/-! The tuned ordinary mean and its projected arity-one norm give the
terminal weighted mean needed by the literal native test observables. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass Classical InnerProductSpace Topology

noncomputable section
namespace FixedMass

local instance physicalTerminalMeanClockReadoutUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 4500000 in
theorem physicalTerminalMeanClock_weighted_le
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m δ α c B ε : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hc : 0 < c)
    (hB : 0 ≤ B) (hε : 0 < ε)
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (strength C : ℝ) {n : ℕ} (q : Fin n → ScreeningRadius) :
    let L := logCutoff ε
    let r := terminalPhysicalRadius ε
    let hr := terminalPhysicalRadius_pos ε
    let S := terminalPhysicalClock c ε
    let ht := mul_pos hα (sq_pos_of_pos hr)
    let μ := physicalScreeningProductLaw P L q
    let init := clampedScreeningInitial hB strength ε C (φ.sample W ε) (φ.measurable_sample W ε)
    let U := physicalScreeningValidOnProduct hm init q
    let D := physicalMixedVZOperators φ W m (r^2) hm (pow_pos hr 2) hB strength ε C q
    let A (x : UnitTorus) := (∫ p, physicalHeatSmoothedKernel ht (D 0 p) (0,x) ∂μ).re
    let Y := ordinaryCumulantNorm 1 r (removeCumulantDiagonal (α*r^2)
      (physicalRelativeCumulant μ ht (fun _ : Fin 1 ↦ D 0) physicalMeanEndpointOrder))
    (∀ p, physicalScreeningGapAt m hm hr δ (U.operator p)) →
    physicalNormalizedMean P L m hm (c*ε) hB strength ε (φ.sample W ε) (φ.measurable_sample W ε)
      q (unitTorusConstantDomain : UnitTorusL2) (C,S) = 0 →
    (∫ p, torusOperatorKernelCoeff (D 0 p) 0 0 ∂μ).re = 0 ∧
    Integrable (fun x ↦ |A x| * ‖x‖^2) ∧ (∫ x, |A x| * ‖x‖^2) ≤ Y := by
  intro L r hr S ht μ init U D A Y hGap hMean
  let raw := physicalScreeningOnProduct m hm init q
  let r₀ := c*ε
  have hr₀ : 0 < r₀ := mul_pos hc hε
  have hR : Real.exp S*r₀ = r := terminalPhysicalClock_radius_eq hc hε
  have hV : ordinaryEffectivePath hm r₀ raw.operator S = D 0 :=
    ordinaryEffectivePath_eq_atRadius hm hr₀ hr raw.operator S hR
  have hMass := physicalArityFullMass_one_scaled_eq_physicalNormalizedMean φ W hm hr₀ ht hδ hB
    strength C L S q (fun p ↦ (physicalScreeningGapAt_congr_radius hm hR _).mpr (hGap p))
  rw [← unitTorusConstantDomain_coe_eq_fourierBasis,hMean,Complex.ofReal_zero,
    physicalArityFullMass_validEffectivePath (r₀ := r₀) P L q hm ht init S,hV] at hMass
  have hCoeff : physicalArityFullMass μ ht (D 0) 1 = 0 :=
    (mul_eq_zero.mp hMass).resolve_left (by exact_mod_cast (pow_ne_zero 2 (mul_pos (Real.exp_pos _) hr₀).ne'))
  have hKernel (p : Ω × (Fin n → UnitTorusCandidate)) :
      kernelPair (D 0 p) (torusOperatorFourierBasis 1 0) (torusOperatorFourierBasis 1 0) =
        torusOperatorKernelCoeff (D 0 p) 0 0 := by
    simp only [kernelPair,torusOperatorKernelCoeff,torusOperatorFourierBasis_apply]
  let F := physicalRelativeCumulant μ ht (fun _ : Fin 1 ↦ D 0) physicalMeanEndpointOrder
  have hInt : (∫ z,F z) = 0 :=
    (integral_physicalRelativeCumulant_eq_arityFullMass_of_validGap φ W hm hr ht hδ hB hε strength C L
      q physicalMeanEndpointOrder (fun p ↦ by
        rw [← physicalScreeningValidOnProduct_operator hm init q p]
        exact hGap p)).trans hCoeff
  have hProj : removeCumulantDiagonal (α*r^2) F = F := by
    funext z
    simp only [removeCumulantDiagonal,compactDiagonalProjection4,hInt,zero_mul,sub_zero]
  let V' := D 0 ∘ validScreeningSample
  let c₀ := δ/r^2
  have hc₀ : 0 < c₀ := div_pos hδ (sq_pos_of_pos hr)
  let M := raw.bound+raw.bound^2*c₀⁻¹
  have hM : 0 ≤ M := add_nonneg raw.bound_nonneg (mul_nonneg (sq_nonneg _) (inv_nonneg.mpr hc₀.le))
  have hV'm (f : UnitTorusL2) : Measurable (fun p ↦ V' p f) :=
    (measurable_physicalMixedVZOperators_apply φ W hm (pow_pos hr 2) hB strength ε C q 0 f).comp
      measurable_validScreeningSample
  have hV' (p : Ω × (Fin n → UnitTorusCandidate)) : ‖V' p‖ ≤ M := by
    have hp : physicalScreeningGapAt m hm hr δ (raw.operator (validScreeningSample p)) := by
      rw [← physicalScreeningValidOnProduct_operator hm init q p]
      exact hGap p
    let p' := validScreeningSample p
    have hh := (effective_fields_norm_le hm (pow_pos hr 2) hc₀ (raw.operator p')
      (raw.operator_inner_symmetric p') hp).1
    exact hh.trans (add_le_add (raw.operator_norm_le p') (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (raw.operator_norm_le p') 2) (inv_nonneg.mpr hc₀.le)))
  have hF := physicalHeatCumulant_comp_validScreeningSample P L q ht (fun _ : Fin 1 ↦ D 0)
  have hCoeff' : physicalArityFullMass μ ht V' 1 = 0 := by
    unfold physicalArityFullMass at hCoeff ⊢
    rw [show physicalHeatCumulant μ ht (fun _ : Fin 1 ↦ V') =
      physicalHeatCumulant μ ht (fun _ : Fin 1 ↦ D 0) from hF]
    exact hCoeff
  have hZero := (physicalArityFullMass_one_eq_testedMean μ ht hM V' hV'm hV').symm.trans hCoeff'
  have hA₀ : (∫ p,torusOperatorKernelCoeff (D 0 p) 0 0 ∂μ).re = 0 := by
    have hh : (∫ p,torusOperatorKernelCoeff (D 0 p) 0 0 ∂μ) = 0 := by
      refine (integral_congr_ae ?_).trans hZero
      filter_upwards [ae_validScreeningSample_eq P L q] with p hp
      change validScreeningSample p = p at hp
      change torusOperatorKernelCoeff (D 0 p) 0 0 =
        kernelPair (D 0 (validScreeningSample p)) (torusOperatorFourierBasis 1 0) (torusOperatorFourierBasis 1 0)
      rw [hp,hKernel]
    rw [hh,Complex.zero_re]
  have hRel : Continuous (physicalHeatCumulant μ ht (fun _ : Fin 1 ↦ D 0)) := by
    rw [← hF]
    exact continuous_physicalHeatCumulant_of_operator_bound μ ht hM _
      (fun _ ↦ hV'm) (fun _ ↦ hV')
  let H (x : UnitTorus) := ∫ p, physicalHeatSmoothedKernel ht (D 0 p) (0,x) ∂μ
  let e (x : UnitTorus) : Fin 1 × Bool → UnitTorus := Fin.cons 0 (fun _ : Fin 1 ↦ x) ∘ physicalMeanEndpointOrder
  have he' (j : Fin 2) :
      Continuous (fun x : UnitTorus ↦ Fin.cons (α := fun _ ↦ UnitTorus) 0 (fun _ : Fin 1 ↦ x) j) := by
    fin_cases j
    · exact continuous_const
    · exact continuous_id
  have he : Continuous e := continuous_pi fun i ↦ he' (physicalMeanEndpointOrder i)
  have hHC : Continuous H := by
    have hEq : H = physicalHeatCumulant μ ht (fun _ : Fin 1 ↦ D 0) ∘ e := by
      funext x
      exact (physicalRelativeCumulant_mean_eq_expectedHeatKernel μ ht (D 0) (fun _ ↦ x)).symm
    rw [hEq]
    exact hRel.comp he
  have hAC : Continuous A := Complex.continuous_re.comp hHC
  have hAI : Integrable (fun x ↦ |A x| * ‖x‖^2) :=
    (hAC.abs.mul (continuous_norm.pow 2)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let w (x : UnitTorus) := uvScaledRelativeWeight r 8 x
  have hwC : Continuous w := (continuous_const.add ((continuous_id.dist continuous_const).div_const r)).pow _
  have hwI : Integrable (fun x ↦ r^2*w x*‖H x‖) :=
    ((continuous_const.mul hwC).mul hHC.norm).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨hA₀,hAI,?_⟩
  have hPoint (x : UnitTorus) : |A x| * ‖x‖^2 ≤ r^2*w x*‖H x‖ := by
    let v := ‖x‖/r
    have hv : 0 ≤ v := div_nonneg (norm_nonneg _) hr.le
    have hv' : 1 ≤ 1+v := le_add_of_nonneg_right hv
    have hW : ‖x‖^2 ≤ r^2*w x := by
      change ‖x‖^2 ≤ r^2*(1+dist x 0/r)^8
      rw [dist_zero_right]
      have h : ‖x‖ = r*v := by dsimp only [v]; field_simp [hr.ne']
      rw [show ‖x‖^2 = r^2*v^2 from (congrArg (·^2) h).trans (mul_pow _ _ _)]
      exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ hv (le_add_of_nonneg_left zero_le_one) 2).trans
        (pow_le_pow_right₀ hv' (by decide : (2:ℕ) ≤ 8))) (sq_nonneg _)
    exact (mul_le_mul (Complex.abs_re_le_norm _) hW (sq_nonneg _) (norm_nonneg _)).trans_eq (mul_comm _ _)
  change _ ≤ ordinaryCumulantNorm 1 r (removeCumulantDiagonal (α*r^2) F)
  rw [hProj,ordinaryCumulantNorm_mean_eq_relative_weighted_integral μ ht (D 0) r]
  calc
    _ ≤ ∫ x,r^2*w x*‖H x‖ := integral_mono hAI hwI hPoint
    _ = _ := by simp_rw [mul_assoc,integral_const_mul]; rfl

end FixedMass
