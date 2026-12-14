import FixedMass.PhysicalTerminalMeanCentering
import FixedMass.PhysicalMixedModeComponents
import FixedMass.PhysicalMeanCovariance

/-! Fixed tested means of the same screened operator used in the terminal law. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ComplexConjugate ENNReal FixedMass InnerProductSpace Topology

noncomputable section
namespace FixedMass

local instance physicalTerminalNormalizedMean_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

set_option maxHeartbeats 1500000 in
theorem physicalEffectivePotential_fixedMode_mean_of_tuned_zero
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {m r δ t B ε : ℝ} (hm : 0 < m) (hr : 0 < r) (hδ : 0 < δ) (ht : 0 < t)
    (hB : 0 ≤ B) (hε : 0 < ε) (strength C L : ℝ)
    {n : ℕ} (q : Fin n → ScreeningRadius) (k l : Grid 4) :
    let μ := physicalScreeningProductLaw P L q
    let U := physicalScreeningOnProduct m hm
      (clampedScreeningInitial hB strength ε C (φ.sample W ε) (φ.measurable_sample W ε)) q
    let V := physicalMixedVZOperators φ W m (r^2) hm (pow_pos hr 2) hB strength ε C q
    let X (k l : Grid 4) (p : Ω × (Fin n → UnitTorusCandidate)) := torusOperatorKernelCoeff (V 0 p) k l
    let F (x : UnitTorus) := (∫ p, physicalHeatSmoothedKernel ht (V 0 p) (0,x) ∂μ).re
    (∀ᵐ p ∂μ, physicalScreeningGapAt m hm hr δ (U.operator p)) →
    (∫ p, X 0 0 p ∂μ).re = 0 →
    Integrable (fun x ↦ |F x| * ‖x‖^2) →
    Integrable (X k l) μ ∧
      ‖∫ p, X k l p ∂μ‖ ≤
        Real.exp (2*t*squareSum (periodicFrequency 1 k)) *
          ((torusOperatorModeLipschitzConstant k : ℝ)^2/2) * ∫ x, |F x| * ‖x‖^2 := by
  intro μ U V X F hGap hZero hFI
  let e (j : Grid 4) := torusOperatorMode 1 j
  let M := U.bound*r^2
  let D := (M+M^2/δ)/r^2
  letI : IsProbabilityMeasure μ := physicalScreeningProductLaw_isProbabilityMeasure P L q
  have hM : 0 ≤ M := mul_nonneg U.bound_nonneg (sq_nonneg r)
  have hSize : U.bound ≤ M/r^2 := by
    dsimp only [M]
    rw [mul_div_cancel_right₀ _ (pow_ne_zero 2 hr.ne')]
  have hVb : ∀ᵐ p ∂μ, ‖V 0 p‖ ≤ D := hGap.mono fun p hp ↦
    effectivePotential_norm_le_of_scaled_gap hm hr hδ hM U p hSize hp
  have hVM (f : UnitTorusL2) : Measurable (fun p ↦ V 0 p f) :=
    measurable_physicalMixedVZOperators_apply φ W hm (pow_pos hr 2) hB strength ε C q 0 f
  have hXM : Measurable (X k l) := measurable_kernelPair hVM (e k) (e l)
  have hI : Integrable (X k l) μ := (integrable_const D).mono' hXM.aestronglyMeasurable (by
    filter_upwards [hVb] with p hp
    have h := kernelPair_norm_le (V 0 p) (e k) (e l)
    rw [(torusOperatorMode_orthonormal 1).norm_eq_one k,(torusOperatorMode_orthonormal 1).norm_eq_one l,
      one_mul,mul_one] at h
    exact h.trans hp)
  refine ⟨hI,?_⟩
  by_cases hkl : l = k
  · subst l
    have hRe : (fun p ↦ X k k p) =ᵐ[μ] fun p ↦ ((X k k p).re : ℂ) := by
      filter_upwards [hGap] with p hp
      have hInv := screenedFactor_isUnit_of_positive_gap hm (pow_pos hr 2)
        (div_pos hδ (pow_pos hr 2)) (U.operator p) (U.operator_inner_symmetric p) hp
      have hs := effectivePotential_inner_symmetric hm (pow_pos hr 2) hInv
        (U.operator_inner_symmetric p) (e k) (e k)
      have hsymm : conj (X k k p) = X k k p :=
        (inner_conj_symm (𝕜 := ℂ) (V 0 p (e k)) (e k)).trans hs
      have h := congrArg Complex.im hsymm
      rw [Complex.conj_im] at h
      apply Complex.ext
      · simp
      · rw [Complex.ofReal_im]
        linarith only [h]
    have hNorm : ‖∫ p, X k k p ∂μ‖ = |(∫ p, X k k p ∂μ).re| := by
      rw [integral_congr_ae hRe,integral_complex_ofReal,Complex.norm_real,Real.norm_eq_abs,Complex.ofReal_re]
    have hSta (a x y : UnitTorus) :
        (∫ p, physicalHeatSmoothedKernel ht (V 0 p) (a+x,a+y) ∂μ) =
          ∫ p, physicalHeatSmoothedKernel ht (V 0 p) (x,y) ∂μ := by
      let z (i : Fin 1 × Bool) := if i.2 then y else x
      have h := physicalMixedVZCumulant_translate_slots ht φ W m (r^2) hm (pow_pos hr 2)
        hB hε strength C L q (fun _ : Fin 1 ↦ 0) z a
      simpa only [physicalHeatCumulant,uvOrderedCumulant_fin_one,Function.comp_apply,z,
        Bool.false_eq_true,if_false,if_true,V,μ] using h
    have hReal := hGap.mono fun p hp f ↦
      physicalMixedVZOperators_conjugation_commutes φ W hm hδ hr hB strength ε C q p 0 f hp
    rw [hNorm]
    exact abs_mean_kernelCoeff_re_le_of_zeroMode ht (V 0) hVM hVb hSta hReal hZero k hFI
  · have hOff : (∫ p, kernelPair
        (effectivePotential (cutoffGreen m (r^2) hm (pow_pos hr 2)) (U.operator p))
        (e k) (e l) ∂μ) = 0 := by
      simpa only [e,torusOperatorFourierBasis_apply] using
        physicalEffectivePotential_offDiagonal_mean_zero φ W m (r^2) hm (pow_pos hr 2)
          hB hε strength C L q k l hkl
    have hOut : X k l = (fun p ↦ kernelPair
        (effectivePotential (cutoffGreen m (r^2) hm (pow_pos hr 2)) (U.operator p)) (e k) (e l)) := rfl
    have hX0 : (∫ p, X k l p ∂μ) = 0 :=
      (congrArg (MeasureTheory.integral μ) hOut).trans hOff
    rw [hX0,norm_zero]
    exact mul_nonneg (mul_nonneg (Real.exp_nonneg _) (div_nonneg (sq_nonneg _) (by norm_num)))
      (integral_nonneg fun x ↦ mul_nonneg (abs_nonneg (F x)) (sq_nonneg ‖x‖))

end FixedMass
