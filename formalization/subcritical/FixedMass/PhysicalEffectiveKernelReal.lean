import FixedMass.PhysicalInverseLocalReality
import FixedMass.PhysicalHeatKernelForm
import FixedMass.ScreeningPhysicalScaleGap
import FixedMass.LogScaleFlow

/-! Reality of the actual smoothed effective kernel. In particular its
real cell pairing uses the same kernel as the complex cumulant flow. -/

open Filter Function MeasureTheory PAM4D
open scoped ComplexConjugate InnerProductSpace FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 850000

private theorem cutoffGreen_mode {m τ : ℝ} (hm : 0 < m) (hτ : 0 < τ) (k : Grid 4) :
    cutoffGreen m τ hm hτ (torusOperatorMode 1 k) =
      (cutoffGreenSymbol τ (massiveFrequency m k) : ℂ) • torusOperatorMode 1 k := by
  let e := torusOperatorFourierBasis 1
  change cutoffGreen m τ hm hτ (torusOperatorMode 1 k) =
    (cutoffGreenSymbol τ (massiveFrequency m k) : ℂ) • torusOperatorMode 1 k
  rw [← torusOperatorFourierBasis_apply]
  apply e.repr.injective
  ext i
  simp only [e,cutoffGreen_repr,HilbertBasis.repr_self,map_smul,lp.coeFn_smul,Pi.smul_apply,
    smul_eq_mul,lp.coeFn_single]
  by_cases h : i = k
  · subst i
    simp
  · simp [Pi.single_eq_of_ne h]

theorem cutoffGreen_conjugation_commutes {m τ : ℝ} (hm : 0 < m) (hτ : 0 < τ)
    (f : UnitTorusL2) :
    unitTorusL2Conjugation (cutoffGreen m τ hm hτ f) =
      cutoffGreen m τ hm hτ (unitTorusL2Conjugation f) := by
  let e := torusOperatorFourierBasis 1
  let K := cutoffGreen m τ hm hτ
  let J := unitTorusL2Conjugation
  have h₁ := ((e.hasSum_repr f).mapL (K.restrictScalars ℝ)).mapL J
  have h₂ := ((e.hasSum_repr f).mapL J).mapL (K.restrictScalars ℝ)
  apply HasSum.unique h₁
  convert h₂ using 1
  ext k : 1
  change J (K (e.repr f k • e k)) = K (J (e.repr f k • e k))
  rw [show e k = torusOperatorMode 1 k from torusOperatorFourierBasis_apply k]
  simp only [K,J,map_smul,unitTorusL2Conjugation_smul,cutoffGreen_mode,
    unitTorusL2Conjugation_mode,Complex.conj_ofReal]
  have h : massiveFrequency m (-k) = massiveFrequency m k := by
    simp only [massiveFrequency,squareSum,periodicFrequency,gridPoint,Pi.neg_apply,
      Int.cast_neg,mul_neg,neg_sq]
  rw [h]

theorem ScreeningPotentialSection.operator_conjugation_commutes {Ω : Type*} [MeasurableSpace Ω]
    (U : ScreeningPotentialSection Ω) (ω : Ω) (f : UnitTorusL2) :
    unitTorusL2Conjugation (U.operator ω f) = U.operator ω (unitTorusL2Conjugation f) := by
  apply Lp.ext
  filter_upwards [unitTorusL2Conjugation_coe (U.operator ω f),U.operator_coe ω f,
    unitTorusL2Conjugation_coe f,U.operator_coe ω (unitTorusL2Conjugation f)] with x h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₄,h₃,map_mul,Complex.conj_ofReal]

theorem effectivePotential_conjugation_commutes {m τ : ℝ} (hm : 0 < m) (hτ : 0 < τ)
    {U : UnitTorusOperator} (hInv : IsUnit (1 - U * cutoffGreen m τ hm hτ))
    (hU : ∀ f, unitTorusL2Conjugation (U f) = U (unitTorusL2Conjugation f)) (f : UnitTorusL2) :
    let V := effectivePotential (cutoffGreen m τ hm hτ) U
    unitTorusL2Conjugation (V f) = V (unitTorusL2Conjugation f) := by
  intro V
  let K := cutoffGreen m τ hm hτ
  let B := (1 - U * K : UnitTorusOperator)
  let A := Ring.inverse B
  let J := unitTorusL2Conjugation
  have h₁ : ∀ g, B (A g) = g := by
    intro g
    change (B*A) g = g
    rw [Ring.mul_inverse_cancel B hInv,ContinuousLinearMap.one_apply]
  have h₂ : ∀ g, A (B g) = g := by
    intro g
    change (A*B) g = g
    rw [Ring.inverse_mul_cancel B hInv,ContinuousLinearMap.one_apply]
  have hB (g : UnitTorusL2) : J (B g) = B (J g) := by
    change J (g - U (K g)) = J g - U (K (J g))
    rw [map_sub]
    simp only [J,K,hU,cutoffGreen_conjugation_commutes hm hτ]
  have hA (g : UnitTorusL2) : J (A g) = A (J g) := by
    apply (show Injective B from (show LeftInverse A B from h₂).injective)
    rw [← hB,h₁,h₁]
  change J (A (U f)) = A (U (J f))
  rw [hA,show J (U f) = U (J f) from hU f]

theorem unitTorusL2Conjugation_physicalHeatVector {t : ℝ} (ht : 0 < t) (x : UnitTorus) :
    unitTorusL2Conjugation (physicalHeatVector ht x) = physicalHeatVector ht x := by
  apply Lp.ext
  filter_upwards [unitTorusL2Conjugation_coe (physicalHeatVector ht x),
    eventuallyEq_physicalHeatVector ht x] with y h₁ h₂
  rw [h₁,h₂]
  exact Complex.conj_ofReal _

theorem inner_unitTorusL2Conjugation (f g : UnitTorusL2) :
    ⟪unitTorusL2Conjugation f,unitTorusL2Conjugation g⟫_ℂ = conj ⟪f,g⟫_ℂ := by
  rw [L2.inner_def,L2.inner_def,← integral_conj]
  apply integral_congr_ae
  filter_upwards [unitTorusL2Conjugation_coe f,unitTorusL2Conjugation_coe g] with x h₁ h₂
  rw [h₁,h₂]
  simp only [RCLike.inner_apply,map_mul,Complex.conj_conj]

theorem physicalHeatSmoothedKernel_real_of_conjugation {t : ℝ} (ht : 0 < t)
    (V : UnitTorusOperator)
    (hV : ∀ f, unitTorusL2Conjugation (V f) = V (unitTorusL2Conjugation f))
    (x y : UnitTorus) :
    let Z := physicalHeatSmoothedKernel ht V (x,y)
    (Z.re : ℂ) = Z := by
  intro Z
  have h := inner_unitTorusL2Conjugation (physicalHeatVector ht x) (V (physicalHeatVector ht y))
  change ⟪unitTorusL2Conjugation (physicalHeatVector ht x),
    unitTorusL2Conjugation (V (physicalHeatVector ht y))⟫_ℂ = conj Z at h
  rw [hV,unitTorusL2Conjugation_physicalHeatVector ht x,unitTorusL2Conjugation_physicalHeatVector ht y] at h
  change Z = conj Z at h
  have hIm := congrArg Complex.im h
  rw [Complex.conj_im] at hIm
  apply Complex.ext
  · exact Complex.ofReal_re Z.re
  · rw [Complex.ofReal_im]
    linarith only [hIm]

theorem physicalHeatSmoothedKernel_effectivePotential_real
    {Ω : Type*} [MeasurableSpace Ω] {m δ r t : ℝ} (hm : 0 < m) (hδ : 0 < δ)
    (hr : 0 < r) (ht : 0 < t) (U : ScreeningPotentialSection Ω) (ω : Ω)
    (hGap : physicalScreeningGapAt m hm hr δ (U.operator ω)) (x y : UnitTorus) :
    let V := effectivePotential (cutoffGreen m (r ^ 2) hm (pow_pos hr 2)) (U.operator ω)
    let Z := physicalHeatSmoothedKernel ht V (x,y)
    (Z.re : ℂ) = Z := by
  intro V Z
  have hInv := screenedFactor_isUnit_of_positive_gap hm (pow_pos hr 2)
    (div_pos hδ (pow_pos hr 2)) (U.operator ω) (U.operator_inner_symmetric ω) hGap
  exact physicalHeatSmoothedKernel_real_of_conjugation ht V
    (effectivePotential_conjugation_commutes hm (pow_pos hr 2) hInv (U.operator_conjugation_commutes ω)) x y

theorem effectiveMarked_conjugation_commutes {m τ : ℝ} (hm : 0 < m) (hτ : 0 < τ)
    {U : UnitTorusOperator} (hInv : IsUnit (1 - U * cutoffGreen m τ hm hτ))
    (hU : ∀ f, unitTorusL2Conjugation (U f) = U (unitTorusL2Conjugation f)) (f : UnitTorusL2) :
    let V := effectiveMarked (cutoffGreen m τ hm hτ) U
    unitTorusL2Conjugation (V f) = V (unitTorusL2Conjugation f) := by
  have hV := effectivePotential_conjugation_commutes hm hτ hInv hU
  simp only [effectiveMarked,ContinuousLinearMap.mul_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.one_apply,map_add,hV,cutoffGreen_conjugation_commutes hm hτ]

theorem physicalHeatSmoothedKernel_effectiveMarked_real
    {Ω : Type*} [MeasurableSpace Ω] {m δ r t : ℝ} (hm : 0 < m) (hδ : 0 < δ)
    (hr : 0 < r) (ht : 0 < t) (U : ScreeningPotentialSection Ω) (ω : Ω)
    (hGap : physicalScreeningGapAt m hm hr δ (U.operator ω)) (x y : UnitTorus) :
    let V := effectiveMarked (cutoffGreen m (r ^ 2) hm (pow_pos hr 2)) (U.operator ω)
    let Z := physicalHeatSmoothedKernel ht V (x,y)
    (Z.re : ℂ) = Z := by
  intro V Z
  have hInv := screenedFactor_isUnit_of_positive_gap hm (pow_pos hr 2)
    (div_pos hδ (pow_pos hr 2)) (U.operator ω) (U.operator_inner_symmetric ω) hGap
  exact physicalHeatSmoothedKernel_real_of_conjugation ht V
    (effectiveMarked_conjugation_commutes hm (pow_pos hr 2) hInv (U.operator_conjugation_commutes ω)) x y

end FixedMass
