import FixedMass.EffectiveScreeningLaw
import PAM4D.TaggedTerminalConjugation
import PAM4D.TestedStationaryCumulant

/-! Fourier consequences of translation and reflection symmetry for
joint laws of effective kernel matrix entries. -/

open Function MeasureTheory PAM4D
open scoped BigOperators ComplexConjugate ContinuousMap ENNReal InnerProductSpace FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩

theorem torusTranslateOperator_coeff_character (a : UnitTorus) (U : UnitTorusOperator)
    (k l : Grid 4) :
    torusOperatorKernelCoeff (torusTranslateOperator a U) k l =
      compactTorusCharacter 1 (l - k) (-a) * torusOperatorKernelCoeff U k l := by
  have hStar : star (compactTorusCharacter 1 k (-a)) = compactTorusCharacter 1 (-k) (-a) :=
    (congrArg (fun f : C(UnitTorus, ℂ) ↦ f (-a))
      (taggedStochasticCharacter4_neg_eq_star (L := 1) k)).symm
  rw [torusTranslateOperator_coeff, hStar, ← compactTorusCharacter_add_modes,
    show -k + l = l - k by abel]

theorem torusReflectOperator_coeff (U : UnitTorusOperator) (k l : Grid 4) :
    torusOperatorKernelCoeff (torusReflectOperator U) k l =
      torusOperatorKernelCoeff U (-k) (-l) := by
  let R := unitTorusReflectionIsometry
  have h := R.inner_map_map (R (torusOperatorMode 1 k)) (U (R (torusOperatorMode 1 l)))
  change ⟪unitTorusReflectionIsometry (unitTorusReflectionIsometry (torusOperatorMode 1 k)),
    unitTorusReflectionIsometry (U (unitTorusReflectionIsometry (torusOperatorMode 1 l)))⟫_ℂ = _
    at h
  rw [unitTorusReflectionIsometry_apply_twice] at h
  simpa only [torusOperatorKernelCoeff, torusReflectOperator_apply,
    torusOperatorFourierBasis_apply, R, unitTorusReflectionIsometry_mode] using h

private theorem compactTorusCharacter_zero_mode (a : UnitTorus) :
    compactTorusCharacter 1 (0 : Grid 4) a = 1 := by
  simp [compactTorusCharacter, periodicFrequency, spatialCharacter, gridPoint]

private theorem compactTorusCharacter_sum_grid {I : Type*}
    (s : Finset I) (k : I → Grid 4) (a : UnitTorus) :
    compactTorusCharacter 1 (∑ i ∈ s, k i) a = ∏ i ∈ s, compactTorusCharacter 1 (k i) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [compactTorusCharacter_zero_mode]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, compactTorusCharacter_add_modes, ih]

theorem exists_unitTorus_character_ne_one {k : Grid 4} (hk : k ≠ 0) :
    ∃ a : UnitTorus, compactTorusCharacter 1 k a ≠ 1 :=
  compactTorusCharacter_nonconstant hk

/-- In a stationary joint Fourier law, a moment can only survive
when the sum of all transferred momenta vanishes. -/
theorem integral_prod_fourierCoeff_eq_zero_of_stationary
    {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] (μ : Measure Ω)
    (A : I → Ω → UnitTorusOperator) (k l : I → Grid 4)
    (hMeas : ∀ i, Measurable (fun ω ↦ torusOperatorKernelCoeff (A i ω) (k i) (l i)))
    (hLaw : ∀ a : UnitTorus,
      μ.map (fun ω i ↦ torusOperatorKernelCoeff (torusTranslateOperator a (A i ω)) (k i) (l i)) =
        μ.map (fun ω i ↦ torusOperatorKernelCoeff (A i ω) (k i) (l i)))
    (hMomentum : (∑ i, (l i - k i)) ≠ 0) :
    (∫ ω, ∏ i, torusOperatorKernelCoeff (A i ω) (k i) (l i) ∂μ) = 0 := by
  let F (ω : Ω) (i : I) := torusOperatorKernelCoeff (A i ω) (k i) (l i)
  let Q (z : I → ℂ) := ∏ i, z i
  have hF : Measurable F := measurable_pi_lambda _ hMeas
  have hQ : Continuous Q := continuous_finset_prod _ fun i _ ↦ continuous_apply i
  obtain ⟨a, ha⟩ := exists_unitTorus_character_ne_one hMomentum
  let G (ω : Ω) (i : I) := torusOperatorKernelCoeff (torusTranslateOperator (-a) (A i ω)) (k i) (l i)
  have hGpoint (ω : Ω) (i : I) : G ω i = compactTorusCharacter 1 (l i - k i) a * F ω i := by
    simpa only [G, F, neg_neg] using torusTranslateOperator_coeff_character (-a) (A i ω) (k i) (l i)
  have hG : Measurable G := measurable_pi_lambda _ fun i ↦ by
    simp_rw [hGpoint]
    exact (hMeas i).const_mul _
  have hEq : (∫ ω, Q (G ω) ∂μ) = ∫ ω, Q (F ω) ∂μ := by
    rw [← integral_map hG.aemeasurable hQ.aestronglyMeasurable,
      show μ.map G = μ.map F from hLaw (-a),
      integral_map hF.aemeasurable hQ.aestronglyMeasurable]
  have hPhase (ω : Ω) : Q (G ω) =
      compactTorusCharacter 1 (∑ i, (l i - k i)) a * Q (F ω) := by
    simp only [Q, hGpoint, Finset.prod_mul_distrib, compactTorusCharacter_sum_grid]
  simp_rw [hPhase] at hEq
  rw [integral_const_mul] at hEq
  have h := sub_mul (compactTorusCharacter 1 (∑ i, (l i - k i)) a) 1 (∫ ω, Q (F ω) ∂μ)
  rw [hEq, one_mul, sub_self] at h
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr ha)

/-- The (k,l) matrix entries of the effective potential, marked
kernel and screened inverse in the same realization. -/
def effectiveFourierEntries (m τ : ℝ) (hm : 0 < m) (hτ : 0 < τ) (U : UnitTorusOperator)
    (k l : Grid 4) : ℂ × ℂ × ℂ :=
  let K := cutoffGreen m τ hm hτ
  (torusOperatorKernelCoeff (effectivePotential K U) k l,
    torusOperatorKernelCoeff (effectiveMarked K U) k l,
    torusOperatorKernelCoeff (screenedInverse m τ hm hτ U) k l)

private def fourierActionRead (k : Grid 4) (v : UnitTorusL2 × UnitTorusL2 × UnitTorusL2) :
    ℂ × ℂ × ℂ :=
  let e := torusOperatorMode 1 k
  (⟪e,v.1⟫_ℂ, ⟪e,v.2.1⟫_ℂ, ⟪e,v.2.2⟫_ℂ)

private theorem measurable_fourierActionRead (k : Grid 4) :
    Measurable (fourierActionRead k) := by
  have h : Measurable (fun v : UnitTorusL2 ↦ ⟪torusOperatorMode 1 k,v⟫_ℂ) :=
    (continuous_const.inner continuous_id).measurable
  exact (h.comp measurable_fst).prodMk ((h.comp (measurable_fst.comp measurable_snd)).prodMk
    (h.comp (measurable_snd.comp measurable_snd)))

private theorem effectiveFourierEntries_eq (m τ : ℝ) (hm : 0 < m) (hτ : 0 < τ)
    (U : UnitTorusOperator) (k l : Grid 4) :
    effectiveFourierEntries m τ hm hτ U k l =
      fourierActionRead k (effectiveAction m τ hm hτ U (torusOperatorMode 1 l)) := by
  simp only [effectiveFourierEntries, fourierActionRead, effectiveAction, torusOperatorKernelCoeff,
    torusOperatorFourierBasis_apply]

theorem effectiveFourierEntries_translate (a : UnitTorus) (m τ : ℝ) (hm : 0 < m) (hτ : 0 < τ)
    (U : UnitTorusOperator) (k l : Grid 4) :
    effectiveFourierEntries m τ hm hτ (torusTranslateOperator a U) k l =
      compactTorusCharacter 1 (l - k) (-a) • effectiveFourierEntries m τ hm hτ U k l := by
  simp only [effectiveFourierEntries, effectivePotential_translate, effectiveMarked_translate,
    screenedInverse_translate, torusTranslateOperator_coeff_character, Prod.smul_mk, smul_eq_mul]

theorem effectiveFourierEntries_reflect (m τ : ℝ) (hm : 0 < m) (hτ : 0 < τ)
    (U : UnitTorusOperator) (k l : Grid 4) :
    effectiveFourierEntries m τ hm hτ (torusReflectOperator U) k l =
      effectiveFourierEntries m τ hm hτ U (-k) (-l) := by
  simp only [effectiveFourierEntries, effectivePotential_reflect, effectiveMarked_reflect,
    screenedInverse_reflect, torusReflectOperator_coeff]

section Physical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem law_physicalEffectiveFourier_translate
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (m τ : ℝ) (hm : 0 < m) (hτ : 0 < τ) {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 < ε)
    (strength counterterm L : ℝ) {n : ℕ} (q : Fin n → ScreeningRadius) (a : UnitTorus)
    {I : Type*} (k l : I → Grid 4) :
    let ξ := φ.sample W ε
    let μ := physicalScreeningProductLaw P L q
    let U := physicalScreeningOnProduct m hm
      (clampedScreeningInitial hB strength ε counterterm ξ (φ.measurable_sample W ε)) q
    μ.map (fun p i ↦ compactTorusCharacter 1 (l i - k i) (-a) •
      effectiveFourierEntries m τ hm hτ (U.operator p) (k i) (l i)) =
      μ.map (fun p i ↦ effectiveFourierEntries m τ hm hτ (U.operator p) (k i) (l i)) := by
  let U := physicalScreeningOnProduct m hm
    (clampedScreeningInitial hB strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)) q
  let D (v : I → UnitTorusL2 × UnitTorusL2 × UnitTorusL2) (i : I) := fourierActionRead (k i) (v i)
  have hD : Measurable D := measurable_pi_lambda _ fun i ↦
    (measurable_fourierActionRead (k i)).comp (measurable_pi_apply i)
  have h := law_physicalEffectiveScreening_translate φ W m τ hm hτ hB hε strength counterterm
    L q a (fun i ↦ torusOperatorMode 1 (l i))
  have h₀ : Measurable (fun p i ↦ effectiveAction m τ hm hτ (U.operator p)
      (torusOperatorMode 1 (l i))) :=
    measurable_pi_lambda _ fun _ ↦ U.measurable_effectiveAction m τ hm hτ _
  have h₁ : Measurable (fun p i ↦ effectiveAction m τ hm hτ (torusTranslateOperator a (U.operator p))
      (torusOperatorMode 1 (l i))) :=
    measurable_pi_lambda _ fun i ↦
      U.measurable_effectiveAction_conjugation (torusTranslationIsometry a) m τ hm hτ
        (torusTranslateOperator_cutoffGreen a m τ hm hτ) (torusOperatorMode 1 (l i))
  have h' := congrArg (Measure.map D) h
  rw [Measure.map_map hD h₁, Measure.map_map hD h₀] at h'
  change (physicalScreeningProductLaw P L q).map (fun p i ↦ fourierActionRead (k i)
      (effectiveAction m τ hm hτ (torusTranslateOperator a (U.operator p)) (torusOperatorMode 1 (l i)))) =
    (physicalScreeningProductLaw P L q).map (fun p i ↦ fourierActionRead (k i)
      (effectiveAction m τ hm hτ (U.operator p) (torusOperatorMode 1 (l i)))) at h'
  simp_rw [← effectiveFourierEntries_eq, effectiveFourierEntries_translate] at h'
  exact h'

theorem law_physicalEffectiveFourier_reflect
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (m τ : ℝ) (hm : 0 < m) (hτ : 0 < τ) {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 < ε)
    (strength counterterm L : ℝ) {n : ℕ} (q : Fin n → ScreeningRadius)
    {I : Type*} (k l : I → Grid 4) :
    let ξ := φ.sample W ε
    let μ := physicalScreeningProductLaw P L q
    let U := physicalScreeningOnProduct m hm
      (clampedScreeningInitial hB strength ε counterterm ξ (φ.measurable_sample W ε)) q
    μ.map (fun p i ↦ effectiveFourierEntries m τ hm hτ (U.operator p) (-k i) (-l i)) =
      μ.map (fun p i ↦ effectiveFourierEntries m τ hm hτ (U.operator p) (k i) (l i)) := by
  let U := physicalScreeningOnProduct m hm
    (clampedScreeningInitial hB strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)) q
  let D (v : I → UnitTorusL2 × UnitTorusL2 × UnitTorusL2) (i : I) := fourierActionRead (k i) (v i)
  have hD : Measurable D := measurable_pi_lambda _ fun i ↦
    (measurable_fourierActionRead (k i)).comp (measurable_pi_apply i)
  have h := law_physicalEffectiveScreening_reflect φ W m τ hm hτ hB hε strength counterterm
    L q (fun i ↦ torusOperatorMode 1 (l i))
  have h₀ : Measurable (fun p i ↦ effectiveAction m τ hm hτ (U.operator p)
      (torusOperatorMode 1 (l i))) :=
    measurable_pi_lambda _ fun _ ↦ U.measurable_effectiveAction m τ hm hτ _
  have hK : unitTorusOperatorConjugation unitTorusReflectionIsometry (cutoffGreen m τ hm hτ) =
      cutoffGreen m τ hm hτ :=
    (unitTorusOperatorConjugation_reflect _).trans (torusReflectOperator_cutoffGreen m τ hm hτ)
  have h₁ : Measurable (fun p i ↦ effectiveAction m τ hm hτ (torusReflectOperator (U.operator p))
      (torusOperatorMode 1 (l i))) := by
    simp_rw [← unitTorusOperatorConjugation_reflect]
    exact measurable_pi_lambda _ fun i ↦
      U.measurable_effectiveAction_conjugation unitTorusReflectionIsometry m τ hm hτ hK _
  have h' := congrArg (Measure.map D) h
  rw [Measure.map_map hD h₁, Measure.map_map hD h₀] at h'
  change (physicalScreeningProductLaw P L q).map (fun p i ↦ fourierActionRead (k i)
      (effectiveAction m τ hm hτ (torusReflectOperator (U.operator p)) (torusOperatorMode 1 (l i)))) =
    (physicalScreeningProductLaw P L q).map (fun p i ↦ fourierActionRead (k i)
      (effectiveAction m τ hm hτ (U.operator p) (torusOperatorMode 1 (l i)))) at h'
  simp_rw [← effectiveFourierEntries_eq, effectiveFourierEntries_reflect] at h'
  exact h'

end Physical
end FixedMass
