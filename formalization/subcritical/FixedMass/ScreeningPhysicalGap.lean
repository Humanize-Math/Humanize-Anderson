import FixedMass.ScreeningPhysicalProperties
import FixedMass.ScreeningGap

/-! Physical forms at one full or partial screening update. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ComplexConjugate ENNReal InnerProductSpace FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 600000

namespace ScreeningPotentialSection

variable {Ω : Type*} [MeasurableSpace Ω]

theorem operator_smul_of_eq_on_nonzero (U : ScreeningPotentialSection Ω) (ω : Ω)
    (f : UnitTorusL2) (a : ℝ)
    (ha : ∀ᵐ x ∂(volume : Measure UnitTorus), f x ≠ 0 → U.value (ω,x) = a) :
    U.operator ω f = (a : ℂ) • f := by
  apply Lp.ext
  filter_upwards [U.operator_coe ω f, Lp.coeFn_smul (a : ℂ) f, ha] with x hU hf hx
  rw [hU, hf, Pi.smul_apply, smul_eq_mul]
  by_cases h : f x = 0
  · simp only [h, mul_zero]
  · rw [hx h]

theorem operator_inner_nonneg (U : ScreeningPotentialSection Ω) (ω : Ω) (f : UnitTorusL2)
    (h : ∀ x, 0 ≤ U.value (ω,x)) :
    0 ≤ (⟪f,U.operator ω f⟫_ℂ).re := by
  have hIntegrable : Integrable (fun x : UnitTorus => ⟪f x, U.operator ω f x⟫_ℂ) :=
    MeasureTheory.L2.integrable_inner f (U.operator ω f)
  rw [MeasureTheory.L2.inner_def]
  change 0 ≤ RCLike.re (∫ x : UnitTorus, ⟪f x, U.operator ω f x⟫_ℂ)
  rw [← integral_re hIntegrable]
  apply integral_nonneg_of_ae
  filter_upwards [U.operator_coe ω f] with x hx
  rw [hx, RCLike.inner_apply']
  change 0 ≤ (conj (f x) * ((U.value (ω,x) : ℂ) * f x)).re
  have hMul : conj (f x) * ((U.value (ω,x) : ℂ) * f x) =
      (U.value (ω,x) : ℂ) * (f x * conj (f x)) := by ring
  rw [hMul, Complex.mul_conj, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, ← Complex.sq_norm]
  exact mul_nonneg (h x) (sq_nonneg _)

theorem incrementSection_value_nonneg (U : ScreeningPotentialSection Ω) (m : ℝ) (hm : 0 < m)
    (q : ScreeningRadius) (c : Ω → UnitTorusCandidate) (hc : Measurable c) (ω : Ω) (x : UnitTorus) :
    0 ≤ (U.incrementSection m hm q c hc).value (ω,x) :=
  addScreeningPotential_nonneg ..

theorem advance_screenedOperator (U : ScreeningPotentialSection Ω) (m : ℝ) (hm : 0 < m)
    (q : ScreeningRadius) (c : Ω → UnitTorusCandidate) (hc : Measurable c) (ω : Ω)
    (τ : ℝ) (hτ : 0 < τ) (f : UnitTorusDomain) :
    screenedOperator m τ hm hτ ((U.advance m hm q c hc).operator ω) f =
      screenedOperator m τ hm hτ (U.operator ω) f +
        (U.incrementSection m hm q c hc).operator ω (f : UnitTorusL2) := by
  rw [U.advance_operator m hm q c hc ω]
  change (regularizedFree m τ hm hτ f -
      (U.operator ω - (U.incrementSection m hm q c hc).operator ω) (f : UnitTorusL2)) =
    (regularizedFree m τ hm hτ f - U.operator ω (f : UnitTorusL2)) + _
  rw [ContinuousLinearMap.sub_apply]
  abel

theorem advance_graphScreenedEnergy (U : ScreeningPotentialSection Ω) (m : ℝ) (hm : 0 < m)
    (q : ScreeningRadius) (c : Ω → UnitTorusCandidate) (hc : Measurable c) (ω : Ω)
    (τ : ℝ) (hτ : 0 < τ) (p : UnitTorusH1Ambient) :
    graphScreenedEnergy m τ hm hτ ((U.advance m hm q c hc).operator ω) p =
      graphScreenedEnergy m τ hm hτ (U.operator ω) p +
        (⟪p.1,(U.incrementSection m hm q c hc).operator ω p.1⟫_ℂ).re := by
  simp only [graphScreenedEnergy, U.advance_operator m hm q c hc ω, ContinuousLinearMap.sub_apply]
  have hOp : freeCorrection m τ hm hτ p.1 -
      (U.operator ω p.1 - (U.incrementSection m hm q c hc).operator ω p.1) =
      (freeCorrection m τ hm hτ p.1 - U.operator ω p.1) +
        (U.incrementSection m hm q c hc).operator ω p.1 := by abel
  rw [hOp, inner_add_right, Complex.add_re, add_assoc]

theorem graphScreenedEnergy_le_advance (U : ScreeningPotentialSection Ω) (m : ℝ) (hm : 0 < m)
    (q : ScreeningRadius) (c : Ω → UnitTorusCandidate) (hc : Measurable c) (ω : Ω)
    (τ : ℝ) (hτ : 0 < τ) (p : UnitTorusH1Ambient) :
    graphScreenedEnergy m τ hm hτ (U.operator ω) p ≤
      graphScreenedEnergy m τ hm hτ ((U.advance m hm q c hc).operator ω) p := by
  rw [U.advance_graphScreenedEnergy m hm q c hc ω τ hτ p]
  exact le_add_of_nonneg_right ((U.incrementSection m hm q c hc).operator_inner_nonneg ω p.1
    (U.incrementSection_value_nonneg m hm q c hc ω))

end ScreeningPotentialSection

/-- The physical bad-patch increment is exactly the claimed scalar
on every L² function localized to that patch. -/
theorem physicalScreeningIncrement_operator_on_bad_patch {Ω : Type*} [MeasurableSpace Ω]
    (m : ℝ) (hm : 0 < m) (q : ScreeningRadius) (U : ScreeningPotentialSection Ω)
    (c : Ω → UnitTorusCandidate) (hc : Measurable c) (ω : Ω) (hWidth : 0 ≤ q.width) (hδ : 0 < q.delta)
    (hMarks : ∀ j, ((c ω).2 j).2 ≤ 1) {y : UnitTorus}
    (p : unitTorusRayleighTest (Metric.closedBall y (q.width / 8)))
    (hBad : q.radius ^ 2 * graphScreenedEnergy m (q.radius ^ 2) hm (pow_pos q.radius_pos 2)
      (U.operator ω) p.1 < 4 * q.delta)
    (f : UnitTorusL2)
    (hLoc : ∀ᵐ x ∂(volume : Measure UnitTorus), f x ≠ 0 → x ∈ Metric.closedBall y (q.width / 8)) :
    (U.incrementSection m hm q c hc).operator ω f = ((2 * q.radius⁻¹ ^ 2 : ℝ) : ℂ) • f := by
  apply (U.incrementSection m hm q c hc).operator_smul_of_eq_on_nonzero
  filter_upwards [hLoc] with x hx
  intro hf
  exact physicalScreeningIncrement_on_bad_patch m hm q U c ω hWidth hδ hMarks p hBad (hx hf)

/-- Good and bad localized unit tests both satisfy the strengthened
post-modification form lower bound. -/
theorem physicalScreeningAdvance_unit_patch_gap {Ω : Type*} [MeasurableSpace Ω]
    (m : ℝ) (hm : 0 < m) (q : ScreeningRadius) (U : ScreeningPotentialSection Ω)
    (c : Ω → UnitTorusCandidate) (hc : Measurable c) (ω : Ω)
    (hWidth : 0 ≤ q.width) (hδ : 0 < q.delta) (hδSmall : 3 * q.delta ≤ 2)
    (hMarks : ∀ j, ((c ω).2 j).2 ≤ 1) {y : UnitTorus}
    (p : unitTorusRayleighTest (Metric.closedBall y (q.width / 8)))
    (hLoc : ∀ᵐ x ∂(volume : Measure UnitTorus), p.1.1 x ≠ 0 → x ∈ Metric.closedBall y (q.width / 8))
    (hBefore : q.delta / q.radius ^ 2 ≤ graphScreenedEnergy m (q.radius ^ 2) hm
      (pow_pos q.radius_pos 2) (U.operator ω) p.1) :
    4 * q.delta / q.radius ^ 2 ≤ graphScreenedEnergy m (q.radius ^ 2) hm
      (pow_pos q.radius_pos 2) ((U.advance m hm q c hc).operator ω) p.1 := by
  let τ := q.radius ^ 2
  have hτ : 0 < τ := pow_pos q.radius_pos 2
  let G := graphScreenedEnergy m τ hm hτ (U.operator ω) p.1
  change q.delta / τ ≤ G at hBefore
  by_cases hBad : τ * G < 4 * q.delta
  · have hInc := physicalScreeningIncrement_operator_on_bad_patch m hm q U c hc ω hWidth hδ hMarks p hBad p.1.1 hLoc
    have hInner : (⟪p.1.1, ((2 * q.radius⁻¹ ^ 2 : ℝ) : ℂ) • p.1.1⟫_ℂ).re = 2 * q.radius⁻¹ ^ 2 := by
      have hSelf : ⟪p.1.1,p.1.1⟫_ℂ = 1 := by simp [inner_self_eq_norm_sq_to_K, p.2.2]
      rw [inner_smul_right, hSelf, mul_one, Complex.ofReal_re]
    rw [U.advance_graphScreenedEnergy m hm q c hc ω τ hτ p.1, hInc, hInner]
    have hGain : 3 * q.delta / τ ≤ 2 * q.radius⁻¹ ^ 2 := by
      rw [inv_pow, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right hδSmall hτ.le
    change 4 * q.delta / τ ≤ G + 2 * q.radius⁻¹ ^ 2
    linarith only [hBefore, hGain, show 4 * q.delta / τ = q.delta / τ + 3 * q.delta / τ by ring]
  · have hGood : 4 * q.delta / τ ≤ G := (div_le_iff₀ hτ).2 (by linarith only [le_of_not_gt hBad])
    exact hGood.trans (U.graphScreenedEnergy_le_advance m hm q c hc ω τ hτ p.1)

end FixedMass
