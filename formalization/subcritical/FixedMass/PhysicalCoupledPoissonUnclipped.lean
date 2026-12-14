import FixedMass.PhysicalPoissonWeightedStages
import FixedMass.PhysicalInverseAnalytic

/-! Identification of the initial clamped phase with the literal
original nonreal resolvent outside the clipping event. -/

open Function MeasureTheory PAM4D Set
open scoped BigOperators ComplexConjugate ContinuousMap FixedMass InnerProductSpace

namespace FixedMass
noncomputable section

local instance physicalCoupledPoissonUnclipped_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem fixedMassPerturbation_eq_neg_clampedScreeningInitial_of_no_clip
    {Ω : Type*} [MeasurableSpace Ω] {B : ℝ} (hB : 0 ≤ B)
    (strength ε counterterm : ℝ) (ξ : Ω → C(UnitTorus, ℂ)) (hξ : Measurable ξ) (ω : Ω)
    (hReal : ∀ x, conj (ξ ω x) = ξ ω x)
    (hClip : clampedPotential B strength ε (ξ ω) = rawPotential strength ε (ξ ω)) :
    fixedMassPerturbation strength ε counterterm (ξ ω) =
      -(clampedScreeningInitial hB strength ε counterterm ξ hξ).operator ω := by
  have hRaw : rawPotential strength ε (ξ ω) = (coupling strength ε : ℂ) • ξ ω := by
    ext x
    change ((coupling strength ε * (ξ ω x).re : ℝ) : ℂ) = (coupling strength ε : ℂ) * ξ ω x
    rw [Complex.ofReal_mul]
    congr 1
    apply Complex.ext <;> simp [Complex.conj_eq_iff_im.mp (hReal x)]
  rw [clampedScreeningInitial_operator_eq,initialEffectivePotential,hClip,hRaw]
  change fixedMassPerturbation strength ε counterterm (ξ ω) = -(torusMultiplicationCLM
    ((coupling strength ε : ℂ) • ξ ω - ContinuousMap.const UnitTorus (counterterm : ℂ)))
  rw [map_sub,map_smul,torusMultiplicationCLM_apply,torusMultiplicationCLM_apply,torusMultiplication_const]
  simp only [fixedMassPerturbation,torusScaledNoiseOperator,torusMultiplicationCLM_apply]
  change (counterterm : ℂ) • (1 : UnitTorusOperator) - (coupling strength ε : ℂ) • torusMultiplication (ξ ω) =
    -((coupling strength ε : ℂ) • torusMultiplication (ξ ω) - (counterterm : ℂ) • (1 : UnitTorusOperator))
  abel

theorem fixedMassResolventPhase_eq_clampedScreening_of_no_clip
    {Ω J : Type*} [MeasurableSpace Ω] {B : ℝ} (hB : 0 ≤ B)
    (m : ℝ) (hm : 0 < m) (strength ε counterterm : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (s : Finset J) (f : J → UnitTorusL2) (ξ : Ω → C(UnitTorus, ℂ)) (hξ : Measurable ξ) (ω : Ω)
    (hReal : ∀ x, conj (ξ ω x) = ξ ω x)
    (hClip : clampedPotential B strength ε (ξ ω) = rawPotential strength ε (ξ ω)) (η : ℝ) :
    fixedMassResolventPhase m hm strength ε counterterm ((σ : ℂ)*Complex.I) (coupling strength ε)
      s (fun _ ↦ 1) f (ξ ω,η) =
      Complex.exp ((η : ℂ)*Complex.I) * physicalScreeningPhaseReadout m hm σ (coupling strength ε) s f
        ((clampedScreeningInitial hB strength ε counterterm ξ hξ).operator ω) := by
  let U := clampedScreeningInitial hB strength ε counterterm ξ hξ
  have hZ : (((σ : ℂ)*Complex.I).im) ≠ 0 := by simp [Complex.mul_im,hσ.ne']
  have hEq : fixedMassShiftedOperator m strength ε counterterm ((σ : ℂ)*Complex.I) (ξ ω) =
      unScreenedOperator m (U.operator ω) - ((σ : ℂ)*Complex.I) • (torusFreeDomain 1).subtype := by
    ext u : 1
    change fixedMassOperator m strength ε counterterm (ξ ω) u - ((σ : ℂ)*Complex.I) • (u : UnitTorusL2) =
      (bareDomainOperator m u - U.operator ω (u : UnitTorusL2)) - ((σ : ℂ)*Complex.I) • (u : UnitTorusL2)
    rw [fixedMassOperator_eq_bare_add_bounded]
    rw [fixedMassPerturbation_eq_neg_clampedScreeningInitial_of_no_clip hB strength ε counterterm ξ hξ ω hReal hClip,
      ContinuousLinearMap.neg_apply,sub_eq_add_neg]
    simp only [U,sub_eq_add_neg]
  have hInv := fixedMassShiftedInverseVersion_isDomainInverse m hm strength ε counterterm _ hZ (ξ ω) hReal
  rw [hEq] at hInv
  have hR := terminalShiftedInverse_eq_of_domainInverse m hm hσ (U.operator_inner_symmetric ω) hInv
  unfold fixedMassResolventPhase physicalScreeningPhaseReadout
  rw [← hR]
  simp only [Complex.ofReal_one,Complex.ofReal_inv,one_mul,Complex.exp_add,mul_comm,U]

set_option maxHeartbeats 2300000 in
theorem norm_fixedMassResolventPhase_expectation_sub_clamped_le
    {Ω J : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {B : ℝ} (hB : 0 ≤ B) (m : ℝ) (hm : 0 < m) (strength ε counterterm : ℝ)
    {σ : ℝ} (hσ : 0 < σ) (hg : 0 < coupling strength ε) (s : Finset J) (f : J → UnitTorusL2)
    (η : Ω → ℝ) (hη : Measurable η) :
    let ξ := φ.sample W ε
    let U := clampedScreeningInitial hB strength ε counterterm ξ (φ.measurable_sample W ε)
    let Z := {ω | clampedPotential B strength ε (ξ ω) ≠ rawPotential strength ε (ξ ω)}
    ‖(∫ p, fixedMassResolventPhase m hm strength ε counterterm ((σ : ℂ)*Complex.I) (coupling strength ε)
        s (fun _ ↦ 1) f (ξ p,η p) ∂P) -
      (∫ p, Complex.exp ((η p : ℂ)*Complex.I) * physicalScreeningPhaseReadout m hm σ (coupling strength ε) s f
        (U.operator p) ∂P)‖ ≤ 2*P.real Z := by
  intro ξ U Z
  let g := coupling strength ε
  let F (p : Ω) := fixedMassResolventPhase m hm strength ε counterterm ((σ : ℂ)*Complex.I) g s (fun _ ↦ 1) f (ξ p,η p)
  let H (p : Ω) := Complex.exp ((η p : ℂ)*Complex.I)*physicalScreeningPhaseReadout m hm σ g s f (U.operator p)
  let E := toMeasurable P Z
  have hFM : Measurable F := (measurable_fixedMassResolventPhase m hm strength ε counterterm _ g s (fun _ ↦ 1) f).comp
    ((φ.measurable_sample W ε).prodMk hη)
  have hHM : Measurable H := by
    have hR := measurable_terminalShiftedInverse_of_apply m hm σ U.operator U.bound_nonneg U.operator_norm_le U.operator_measurable
    apply ((Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).measurable.comp hη).mul
    unfold physicalScreeningPhaseReadout
    apply Complex.continuous_exp.measurable.comp
    apply Measurable.mul_const
    apply Measurable.const_mul
    exact Finset.measurable_sum _ fun j _ ↦ (innerSL ℂ (f j)).measurable.comp (hR.apply_continuousLinearMap (f j))
  have hZ : 0 < (((σ : ℂ)*Complex.I).im) := by simp [Complex.mul_im,hσ]
  have hReal (p : Ω) (x : UnitTorus) : conj (ξ p x) = ξ p x :=
    Complex.conj_eq_iff_im.mpr (φ.sample_real W ε p x)
  have hFB (p : Ω) : ‖F p‖ ≤ 1 :=
    norm_fixedMassResolventPhase_le_one m hm strength ε counterterm g hg hZ s (fun _ ↦ 1) f
      (fun _ _ ↦ zero_le_one) (ξ p,η p) (hReal p)
  have hHB (p : Ω) : ‖H p‖ ≤ 1 := by
    change ‖Complex.exp ((η p : ℂ)*Complex.I)*physicalScreeningPhaseReadout m hm σ g s f (U.operator p)‖ ≤ 1
    rw [norm_mul,Complex.norm_exp]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,
      Real.exp_zero,one_mul]
    exact norm_physicalScreeningPhaseReadout_le_one m hm hσ hg s f _ (U.operator_inner_symmetric p)
  have hPoint (p : Ω) : ‖F p-H p‖ ≤ E.indicator (fun _ ↦ (2 : ℝ)) p := by
    by_cases hp : p ∈ E
    · rw [indicator_of_mem hp]
      exact (norm_sub_le _ _).trans ((add_le_add (hFB p) (hHB p)).trans_eq (by norm_num))
    · have hp' : p ∉ Z := fun hp' ↦ hp (subset_toMeasurable P Z hp')
      have hEq : F p = H p := fixedMassResolventPhase_eq_clampedScreening_of_no_clip hB m hm strength ε counterterm
        hσ s f ξ (φ.measurable_sample W ε) p (hReal p) (not_not.mp hp') (η p)
      rw [hEq,sub_self,norm_zero,indicator_of_not_mem hp]
  have hFI : Integrable F P := (integrable_const (1 : ℝ)).mono' hFM.aestronglyMeasurable (ae_of_all _ hFB)
  have hHI : Integrable H P := (integrable_const (1 : ℝ)).mono' hHM.aestronglyMeasurable (ae_of_all _ hHB)
  have hE : MeasurableSet E := measurableSet_toMeasurable _ _
  change ‖(∫ p, F p ∂P)-(∫ p, H p ∂P)‖ ≤ _
  rw [← integral_sub hFI hHI]
  calc
    _ ≤ ∫ p, E.indicator (fun _ ↦ (2 : ℝ)) p ∂P :=
      norm_integral_le_of_norm_le ((integrable_const _).indicator hE) (ae_of_all _ hPoint)
    _ = 2*P.real Z := by rw [integral_indicator_const _ hE,smul_eq_mul,Measure.real_def,measure_toMeasurable,mul_comm]; rfl

end
end FixedMass
