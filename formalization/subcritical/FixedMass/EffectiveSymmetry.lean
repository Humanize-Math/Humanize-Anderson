import FixedMass.ScreeningPathReflection
import FixedMass.ScreeningMultiplication

/-! Equivariance and Borel action probes of the actual effective
potential, marked kernel, and screened resolvent. -/

open Function MeasureTheory PAM4D
open scoped ENNReal FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩

theorem ringEquiv_map_totalInverse {A B : Type*} [Ring A] [Ring B]
    (e : A ≃+* B) (a : A) : e (Ring.inverse a) = Ring.inverse (e a) := by
  by_cases ha : IsUnit a
  · have hb : IsUnit (e a) := ha.map e.toRingHom
    calc
      e (Ring.inverse a) =
          e (Ring.inverse a) * (e a * Ring.inverse (e a)) := by
        rw [Ring.mul_inverse_cancel _ hb, mul_one]
      _ = (e (Ring.inverse a) * e a) * Ring.inverse (e a) := by rw [mul_assoc]
      _ = Ring.inverse (e a) := by rw [← map_mul, Ring.inverse_mul_cancel _ ha, map_one, one_mul]
  · have hb : ¬IsUnit (e a) := fun h ↦ ha (by simpa using h.map e.symm.toRingHom)
    rw [Ring.inverse_non_unit _ ha, Ring.inverse_non_unit _ hb, map_zero]

private def conjugateTorusOperator (T : UnitTorusL2 ≃ₗᵢ[ℂ] UnitTorusL2) (U : UnitTorusOperator) :
    UnitTorusOperator :=
  T.toLinearIsometry.toContinuousLinearMap.comp
    (U.comp T.symm.toLinearIsometry.toContinuousLinearMap)

private theorem conjugateTorusOperator_apply (T : UnitTorusL2 ≃ₗᵢ[ℂ] UnitTorusL2)
    (U : UnitTorusOperator) (f : UnitTorusL2) :
    conjugateTorusOperator T U f = T (U (T.symm f)) := rfl

/-- Unitary conjugation as a ring equivalence, including at the
noninvertible points of Mathlib's totalized inverse. -/
def unitTorusOperatorConjugation (T : UnitTorusL2 ≃ₗᵢ[ℂ] UnitTorusL2) :
    UnitTorusOperator ≃+* UnitTorusOperator where
  toFun := conjugateTorusOperator T
  invFun := conjugateTorusOperator T.symm
  left_inv U := by
    ext f : 1
    simp only [conjugateTorusOperator_apply, LinearIsometryEquiv.symm_apply_apply,
      LinearIsometryEquiv.symm_symm]
  right_inv U := by
    ext f : 1
    simp only [conjugateTorusOperator_apply, LinearIsometryEquiv.apply_symm_apply,
      LinearIsometryEquiv.symm_symm]
  map_mul' U V := by
    ext f : 1
    simp only [conjugateTorusOperator_apply, ContinuousLinearMap.mul_apply,
      LinearIsometryEquiv.symm_apply_apply]
  map_add' U V := by
    ext f : 1
    simp only [conjugateTorusOperator_apply, ContinuousLinearMap.add_apply, map_add]

@[simp] theorem unitTorusOperatorConjugation_apply (T : UnitTorusL2 ≃ₗᵢ[ℂ] UnitTorusL2)
    (U : UnitTorusOperator) (f : UnitTorusL2) :
    unitTorusOperatorConjugation T U f = T (U (T.symm f)) := rfl

theorem unitTorusOperatorConjugation_translate (a : UnitTorus) (U : UnitTorusOperator) :
    unitTorusOperatorConjugation (torusTranslationIsometry a) U = torusTranslateOperator a U :=
  rfl

theorem unitTorusOperatorConjugation_reflect (U : UnitTorusOperator) :
    unitTorusOperatorConjugation unitTorusReflectionIsometry U = torusReflectOperator U := by
  ext f : 1
  simp only [unitTorusOperatorConjugation_apply, unitTorusReflectionIsometry_symm,
    torusReflectOperator_apply]

theorem torusTranslateOperator_cutoffGreen (a : UnitTorus)
    (m τ : ℝ) (hm : 0 < m) (hτ : 0 < τ) :
    torusTranslateOperator a (cutoffGreen m τ hm hτ) = cutoffGreen m τ hm hτ := by
  unfold cutoffGreen
  exact torusTranslateOperator_fourierMultiplier a _ _ _

theorem torusReflectOperator_cutoffGreen (m τ : ℝ) (hm : 0 < m) (hτ : 0 < τ) :
    torusReflectOperator (cutoffGreen m τ hm hτ) = cutoffGreen m τ hm hτ := by
  unfold cutoffGreen
  apply torusReflectOperator_fourierMultiplier
  intro k
  have hSquare : squareSum (periodicFrequency 1 (-k)) = squareSum (periodicFrequency 1 k) := by
    simp [periodicFrequency_neg_reflection, squareSum]
  simp [massiveFrequency, hSquare]

theorem effectivePotential_conjugation (T : UnitTorusL2 ≃ₗᵢ[ℂ] UnitTorusL2)
    {K : UnitTorusOperator} (hK : unitTorusOperatorConjugation T K = K)
    (U : UnitTorusOperator) :
    effectivePotential K (unitTorusOperatorConjugation T U) =
      unitTorusOperatorConjugation T (effectivePotential K U) := by
  simp only [effectivePotential, map_mul, ringEquiv_map_totalInverse, map_sub, map_one, hK]

theorem effectiveMarked_conjugation (T : UnitTorusL2 ≃ₗᵢ[ℂ] UnitTorusL2)
    {K : UnitTorusOperator} (hK : unitTorusOperatorConjugation T K = K)
    (U : UnitTorusOperator) :
    effectiveMarked K (unitTorusOperatorConjugation T U) =
      unitTorusOperatorConjugation T (effectiveMarked K U) := by
  simp only [effectiveMarked, map_mul, map_one, map_add, hK, effectivePotential_conjugation T hK]

theorem screenedInverse_conjugation (T : UnitTorusL2 ≃ₗᵢ[ℂ] UnitTorusL2)
    (m τ : ℝ) (hm : 0 < m) (hτ : 0 < τ)
    (hK : unitTorusOperatorConjugation T (cutoffGreen m τ hm hτ) = cutoffGreen m τ hm hτ)
    (U : UnitTorusOperator) :
    screenedInverse m τ hm hτ (unitTorusOperatorConjugation T U) =
      unitTorusOperatorConjugation T (screenedInverse m τ hm hτ U) := by
  simp only [screenedInverse, map_mul, ringEquiv_map_totalInverse, map_sub, map_one, hK]

theorem effectivePotential_translate (a : UnitTorus) (m τ : ℝ) (hm : 0 < m) (hτ : 0 < τ)
    (U : UnitTorusOperator) :
    effectivePotential (cutoffGreen m τ hm hτ) (torusTranslateOperator a U) =
      torusTranslateOperator a (effectivePotential (cutoffGreen m τ hm hτ) U) :=
  effectivePotential_conjugation (torusTranslationIsometry a)
    (torusTranslateOperator_cutoffGreen a m τ hm hτ) U

theorem effectiveMarked_translate (a : UnitTorus) (m τ : ℝ) (hm : 0 < m) (hτ : 0 < τ)
    (U : UnitTorusOperator) :
    effectiveMarked (cutoffGreen m τ hm hτ) (torusTranslateOperator a U) =
      torusTranslateOperator a (effectiveMarked (cutoffGreen m τ hm hτ) U) :=
  effectiveMarked_conjugation (torusTranslationIsometry a)
    (torusTranslateOperator_cutoffGreen a m τ hm hτ) U

theorem screenedInverse_translate (a : UnitTorus) (m τ : ℝ) (hm : 0 < m) (hτ : 0 < τ)
    (U : UnitTorusOperator) :
    screenedInverse m τ hm hτ (torusTranslateOperator a U) =
      torusTranslateOperator a (screenedInverse m τ hm hτ U) :=
  screenedInverse_conjugation (torusTranslationIsometry a) m τ hm hτ
    (torusTranslateOperator_cutoffGreen a m τ hm hτ) U

theorem effectivePotential_reflect (m τ : ℝ) (hm : 0 < m) (hτ : 0 < τ)
    (U : UnitTorusOperator) :
    effectivePotential (cutoffGreen m τ hm hτ) (torusReflectOperator U) =
      torusReflectOperator (effectivePotential (cutoffGreen m τ hm hτ) U) := by
  have hK : unitTorusOperatorConjugation unitTorusReflectionIsometry (cutoffGreen m τ hm hτ) =
      cutoffGreen m τ hm hτ :=
    (unitTorusOperatorConjugation_reflect _).trans (torusReflectOperator_cutoffGreen m τ hm hτ)
  simpa only [unitTorusOperatorConjugation_reflect] using
    effectivePotential_conjugation unitTorusReflectionIsometry hK U

theorem effectiveMarked_reflect (m τ : ℝ) (hm : 0 < m) (hτ : 0 < τ)
    (U : UnitTorusOperator) :
    effectiveMarked (cutoffGreen m τ hm hτ) (torusReflectOperator U) =
      torusReflectOperator (effectiveMarked (cutoffGreen m τ hm hτ) U) := by
  have hK : unitTorusOperatorConjugation unitTorusReflectionIsometry (cutoffGreen m τ hm hτ) =
      cutoffGreen m τ hm hτ :=
    (unitTorusOperatorConjugation_reflect _).trans (torusReflectOperator_cutoffGreen m τ hm hτ)
  simpa only [unitTorusOperatorConjugation_reflect] using
    effectiveMarked_conjugation unitTorusReflectionIsometry hK U

theorem screenedInverse_reflect (m τ : ℝ) (hm : 0 < m) (hτ : 0 < τ)
    (U : UnitTorusOperator) :
    screenedInverse m τ hm hτ (torusReflectOperator U) =
      torusReflectOperator (screenedInverse m τ hm hτ U) := by
  have hK : unitTorusOperatorConjugation unitTorusReflectionIsometry (cutoffGreen m τ hm hτ) =
      cutoffGreen m τ hm hτ :=
    (unitTorusOperatorConjugation_reflect _).trans (torusReflectOperator_cutoffGreen m τ hm hτ)
  simpa only [unitTorusOperatorConjugation_reflect] using
    screenedInverse_conjugation unitTorusReflectionIsometry m τ hm hτ hK U

section Measurability

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Measurable action of the effective potential through its
totalized formula, valid on the entire sample space. -/
theorem measurable_effectivePotential_total_apply (U : Ω → UnitTorusOperator)
    {M : ℝ} (hM : 0 ≤ M) (hU : ∀ ω, ‖U ω‖ ≤ M)
    (hApply : ∀ u, Measurable (fun ω ↦ U ω u))
    (m τ : ℝ) (hm : 0 < m) (hτ : 0 < τ) (u : UnitTorusL2) :
    Measurable (fun ω ↦ effectivePotential (cutoffGreen m τ hm hτ) (U ω) u) := by
  let R (ω : Ω) := Ring.inverse (1 - U ω * cutoffGreen m τ hm hτ)
  have hR : Measurable R := measurable_unitTorusOperator_inverse.comp
    ((continuous_const.sub continuous_id).measurable.comp
      (measurable_mul_cutoffGreen_of_apply U hM hU hApply m τ hm hτ))
  exact measurable_operator_apply_random R (fun f ↦ hR.apply_continuousLinearMap f) (hApply u)

theorem measurable_effectiveMarked_total_apply (U : Ω → UnitTorusOperator)
    {M : ℝ} (hM : 0 ≤ M) (hU : ∀ ω, ‖U ω‖ ≤ M)
    (hApply : ∀ u, Measurable (fun ω ↦ U ω u))
    (m τ : ℝ) (hm : 0 < m) (hτ : 0 < τ) (u : UnitTorusL2) :
    Measurable (fun ω ↦ effectiveMarked (cutoffGreen m τ hm hτ) (U ω) u) := by
  let K := cutoffGreen m τ hm hτ
  let V (ω : Ω) := effectivePotential K (U ω)
  have hV : ∀ v, Measurable (fun ω ↦ V ω v) :=
    measurable_effectivePotential_total_apply U hM hU hApply m τ hm hτ
  let p (ω : Ω) : UnitTorusL2 := u + K (V ω u)
  have hp : Measurable p := measurable_const.add (K.continuous.measurable.comp (hV u))
  change Measurable (fun ω ↦ p ω + V ω (K (p ω)))
  exact hp.add (measurable_operator_apply_random V hV (K.continuous.measurable.comp hp))

end Measurability
end FixedMass
