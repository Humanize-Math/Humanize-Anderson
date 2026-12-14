import FixedMass.ScreeningPhysicalFreshMarks
import FixedMass.OrdinaryCumulantFlow
import FixedMass.EffectiveSymmetry
import PAM4D.StochasticBareMassPath

/-! Continuity of the actual normalized mean on an interval with a
fixed prefix of screening modifications, v9, §9.1. -/

open Filter Function MeasureTheory PAM4D
open scoped ContinuousMap FixedMass InnerProductSpace Topology

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem physicalScreeningPath_bound {Ω : Type*} [MeasurableSpace Ω]
    (m : ℝ) (hm : 0 < m) (U : ScreeningPotentialSection Ω) (q : List (ScreeningStep Ω)) :
    (physicalScreeningPath m hm U q).bound = U.bound + (q.map fun x ↦ 2 * x.radius.radius⁻¹ ^ 2).sum := by
  induction q generalizing U with
  | nil => simp [physicalScreeningPath]
  | cons s ss ih =>
    rw [physicalScreeningPath, ih]
    simp [ScreeningPotentialSection.advance, add_assoc]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

def physicalNormalizedMean (P : Measure Ω) (L m : ℝ) (hm : 0 < m) (r₀ : ℝ)
    {B : ℝ} (hB : 0 ≤ B) (strength ε : ℝ) (ξ : Ω → C(UnitTorus, ℂ)) (hξ : Measurable ξ)
    {n : ℕ} (q : Fin n → ScreeningRadius) (f : UnitTorusL2) (y : ℝ × ℝ) : ℝ :=
  let U := physicalScreeningOnProduct m hm (clampedScreeningInitial hB strength ε y.1 ξ hξ) q
  ∫ p, cutoffTime r₀ y.2 * (kernelPair (effectivePotential (cutoffGreenLog m hm r₀ y.2) (U.operator p)) f f).re
    ∂physicalScreeningProductLaw P L q

set_option maxHeartbeats 850000 in
theorem continuousWithinAt_physicalNormalizedMean (L m : ℝ) (hm : 0 < m) {r₀ : ℝ} (hr : 0 < r₀)
    {B : ℝ} (hB : 0 ≤ B) (strength ε : ℝ) (ξ : Ω → C(UnitTorus, ℂ)) (hξ : Measurable ξ)
    {n : ℕ} (q : Fin n → ScreeningRadius) (f : UnitTorusL2) (D₀ : Set (ℝ × ℝ)) (x : ℝ × ℝ)
    (hx : x ∈ D₀) {c : ℝ} (hc : 0 < c)
    (hGap : ∀ᶠ y : ℝ × ℝ in 𝓝[D₀] x, ∀ᵐ p ∂physicalScreeningProductLaw P L q, ∀ u : UnitTorusDomain,
      c * ‖(u : UnitTorusL2)‖ ^ 2 ≤
        (⟪(u : UnitTorusL2), screenedOperator m (cutoffTime r₀ y.2) hm (cutoffTime_pos hr y.2)
          ((physicalScreeningOnProduct m hm (clampedScreeningInitial hB strength ε y.1 ξ hξ) q).operator p) u⟫_ℂ).re) :
    ContinuousWithinAt (physicalNormalizedMean P L m hm r₀ hB strength ε ξ hξ q f) D₀ x := by
  let U (C : ℝ) := physicalScreeningOnProduct m hm (clampedScreeningInitial hB strength ε C ξ hξ) q
  let F (y : ℝ × ℝ) (A : UnitTorusOperator) (_ : Ω × (Fin n → UnitTorusCandidate)) :=
    cutoffTime r₀ y.2 * (kernelPair (effectivePotential (cutoffGreenLog m hm r₀ y.2) A) f f).re
  let s := (screeningProductSteps (Ω := Ω) q).map fun a ↦ 2 * a.radius.radius⁻¹ ^ 2
  let D := B / ε ^ 2 + (|x.1| + 1) + s.sum
  let T := cutoffTime r₀ x.2 + 1
  have hτ : ContinuousAt (fun y : ℝ × ℝ ↦ cutoffTime r₀ y.2) x :=
    (hasDerivAt_cutoffTime r₀ x.2).continuousAt.comp continuous_snd.continuousAt
  have hK : ContinuousAt (fun y : ℝ × ℝ ↦ cutoffGreenLog m hm r₀ y.2) x :=
    (hasDerivAt_cutoffGreenLog hm hr x.2).continuousAt.comp continuous_snd.continuousAt
  have hCut (y : ℝ × ℝ) : cutoffGreenLog m hm r₀ y.2 =
      cutoffGreen m (cutoffTime r₀ y.2) hm (cutoffTime_pos hr y.2) :=
    cutoffGreenPath_of_pos hm (cutoffTime_pos hr y.2)
  have hLocalBound : ∀ᶠ y : ℝ × ℝ in 𝓝 x, ∀ p, ‖(U y.1).operator p‖ ≤ D := by
    have hAbs : ContinuousAt (fun y : ℝ × ℝ ↦ |y.1|) x := continuous_fst.abs.continuousAt
    filter_upwards [hAbs.eventually_lt (continuousAt_const (y := |x.1| + 1))
      (lt_add_of_pos_right _ zero_lt_one)] with y hy
    intro p
    refine ((U y.1).operator_norm_le p).trans ?_
    rw [show (U y.1).bound = B / ε ^ 2 + |y.1| + s.sum by
      dsimp only [U]; rw [physicalScreeningOnProduct_eq_path, physicalScreeningPath_bound]; rfl]
    exact add_le_add_right (add_le_add_left hy.le _) _
  change ContinuousWithinAt (fun y ↦ ∫ p, F y ((U y.1).operator p) p ∂physicalScreeningProductLaw P L q) D₀ x
  apply continuousWithinAt_physicalScreeningOnProduct_expectation P L m hm x hB strength ε ξ hξ q D₀ F
    (M := T * (‖f‖ * (D + D ^ 2 * c⁻¹) * ‖f‖))
  · filter_upwards [hGap.self_of_nhdsWithin hx] with p hGapX
    let A (y : ℝ × ℝ) := (U x.1).operator p - ((y.1 - x.1 : ℝ) : ℂ) • (1 : UnitTorusOperator)
    have hAx : A x = (U x.1).operator p := by simp [A]
    have hA : Continuous A := continuous_const.sub (((Complex.continuous_ofReal.comp
      (continuous_fst.sub continuous_const))).smul continuous_const)
    have hI : IsUnit (1 - A x * cutoffGreenLog m hm r₀ x.2) := by
      rw [hAx, hCut]
      exact screenedFactor_isUnit_of_positive_gap hm (cutoffTime_pos hr x.2) hc _
        ((U x.1).operator_inner_symmetric p) hGapX
    obtain ⟨k, hk⟩ := hI
    have hInv : ContinuousAt (Ring.inverse : UnitTorusOperator → UnitTorusOperator)
        (1 - A x * cutoffGreenLog m hm r₀ x.2) := by
      rw [← hk]
      exact (hasFDerivAt_ringInverse (𝕜 := ℝ) k).continuousAt
    have hLin : ContinuousAt (fun y : ℝ × ℝ ↦ (1 : UnitTorusOperator) - A y * cutoffGreenLog m hm r₀ y.2) x :=
      continuousAt_const.sub (hA.continuousAt.mul hK)
    have hRing : ContinuousAt (fun y : ℝ × ℝ ↦ Ring.inverse (1 - A y * cutoffGreenLog m hm r₀ y.2)) x :=
      ContinuousAt.comp' (f := fun y : ℝ × ℝ ↦ 1 - A y * cutoffGreenLog m hm r₀ y.2) hInv hLin
    have hV : ContinuousAt (fun y ↦ effectivePotential (cutoffGreenLog m hm r₀ y.2) (A y)) x :=
      hRing.mul hA.continuousAt
    have hPair : Continuous (fun V : UnitTorusOperator ↦ (kernelPair V f f).re) :=
      Complex.continuous_re.comp ((innerSL ℂ f).continuous.comp (ContinuousLinearMap.apply ℂ UnitTorusL2 f).continuous)
    exact hτ.mul (hPair.continuousAt.comp hV)
  · intro y
    have hV := measurable_effectivePotential_total_apply (U y.1).operator (U y.1).bound_nonneg
      (U y.1).operator_norm_le (U y.1).operator_measurable m (cutoffTime r₀ y.2) hm (cutoffTime_pos hr y.2)
    simpa only [F, hCut] using measurable_const.mul
      (Complex.continuous_re.measurable.comp (measurable_kernelPair hV f f))
  · filter_upwards [hLocalBound.filter_mono nhdsWithin_le_nhds, hGap,
      (hτ.eventually_lt (continuousAt_const (y := T))
        (lt_add_of_pos_right _ zero_lt_one)).filter_mono nhdsWithin_le_nhds] with y hy hgy hty
    filter_upwards [hgy] with p hp
    have hV := (effective_fields_norm_le hm (cutoffTime_pos hr y.2) hc ((U y.1).operator p)
      ((U y.1).operator_inner_symmetric p) hp).1
    have hVb : ‖effectivePotential (cutoffGreenLog m hm r₀ y.2) ((U y.1).operator p)‖ ≤ D + D ^ 2 * c⁻¹ := by
      rw [hCut]
      exact hV.trans (add_le_add (hy p) (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (hy p) 2) (inv_nonneg.mpr hc.le)))
    change ‖cutoffTime r₀ y.2 * (kernelPair (effectivePotential (cutoffGreenLog m hm r₀ y.2)
      ((U y.1).operator p)) f f).re‖ ≤ _
    rw [norm_mul, Real.norm_of_nonneg (cutoffTime_pos hr y.2).le, Real.norm_eq_abs]
    refine mul_le_mul hty.le ((Complex.abs_re_le_norm _).trans ((kernelPair_norm_le _ _ _).trans ?_))
      (abs_nonneg _) (zero_le_one.trans (le_add_of_nonneg_left (cutoffTime_pos hr x.2).le))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hVb (norm_nonneg _)) (norm_nonneg _)

theorem continuousAt_physicalNormalizedMean (L m : ℝ) (hm : 0 < m) {r₀ : ℝ} (hr : 0 < r₀)
    {B : ℝ} (hB : 0 ≤ B) (strength ε : ℝ) (ξ : Ω → C(UnitTorus, ℂ)) (hξ : Measurable ξ)
    {n : ℕ} (q : Fin n → ScreeningRadius) (f : UnitTorusL2) (x : ℝ × ℝ) {c : ℝ} (hc : 0 < c)
    (hGap : ∀ᶠ y : ℝ × ℝ in 𝓝 x, ∀ᵐ p ∂physicalScreeningProductLaw P L q, ∀ u : UnitTorusDomain,
      c * ‖(u : UnitTorusL2)‖ ^ 2 ≤
        (⟪(u : UnitTorusL2), screenedOperator m (cutoffTime r₀ y.2) hm (cutoffTime_pos hr y.2)
          ((physicalScreeningOnProduct m hm (clampedScreeningInitial hB strength ε y.1 ξ hξ) q).operator p) u⟫_ℂ).re) :
    ContinuousAt (physicalNormalizedMean P L m hm r₀ hB strength ε ξ hξ q f) x := by
  simpa only [nhdsWithin_univ, continuousWithinAt_univ] using
    continuousWithinAt_physicalNormalizedMean L m hm hr hB strength ε ξ hξ q f
      Set.univ x (Set.mem_univ _) hc (by simpa only [nhdsWithin_univ] using hGap)

set_option maxHeartbeats 850000 in
theorem physicalNormalizedMean_hasDerivAt_logScale (L m : ℝ) (hm : 0 < m) {r₀ : ℝ} (hr : 0 < r₀)
    {B : ℝ} (hB : 0 ≤ B) (strength ε : ℝ) (ξ : Ω → C(UnitTorus, ℂ)) (hξ : Measurable ξ)
    {n : ℕ} (q : Fin n → ScreeningRadius) (f : UnitTorusL2) (C : ℝ) {s δ c : ℝ}
    (hδ : 0 < δ) (hc : 0 < c)
    (hGap : ∀ t ∈ Metric.ball s δ, ∀ p (u : UnitTorusDomain),
      c * ‖(u : UnitTorusL2)‖ ^ 2 ≤
        (⟪(u : UnitTorusL2), screenedOperator m (cutoffTime r₀ t) hm (cutoffTime_pos hr t)
          ((physicalScreeningOnProduct m hm (clampedScreeningInitial hB strength ε C ξ hξ) q).operator p) u⟫_ℂ).re) :
    let μ := physicalScreeningProductLaw P L q
    let U := physicalScreeningOnProduct m hm (clampedScreeningInitial hB strength ε C ξ hξ) q
    let V := ordinaryEffectivePath hm r₀ U.operator s
    let a (t : ℝ) := physicalNormalizedMean P L m hm r₀ hB strength ε ξ hξ q f (C, t)
    HasDerivAt a (2 * a s + cutoffTime r₀ s * ∫ p,
      (kernelPair (V p * cutoffHeatLog m hr s * V p) f f).re ∂μ) s := by
  classical
  intro μ U V a
  let τ := cutoffTime r₀
  let K := cutoffGreenLog m hm r₀
  let H := cutoffHeatLog m hr
  let W := ordinaryEffectivePath hm r₀ U.operator
  let F (t : ℝ) (p : Ω × (Fin n → UnitTorusCandidate)) := kernelPair (W t p) f f
  let J (p : Ω × (Fin n → UnitTorusCandidate)) := kernelPair (V p * H s * V p) f f
  let D := U.bound + U.bound ^ 2 * c⁻¹ + 2 * τ (s + δ)
  have hD₁ : U.bound + U.bound ^ 2 * c⁻¹ ≤ D :=
    le_add_of_nonneg_right (mul_nonneg (by norm_num) (cutoffTime_pos hr _).le)
  have hD₂ : 2 * τ (s + δ) ≤ D := le_add_of_nonneg_left
    (add_nonneg U.bound_nonneg (mul_nonneg (sq_nonneg _) (inv_nonneg.mpr hc.le)))
  have hD : 0 ≤ D := (mul_nonneg (by norm_num) (cutoffTime_pos hr _).le).trans hD₂
  have hK (t : ℝ) : K t = cutoffGreen m (τ t) hm (cutoffTime_pos hr t) := cutoffGreenPath_of_pos hm _
  have hUnit (t : ℝ) (ht : t ∈ Metric.ball s δ) (p : Ω × (Fin n → UnitTorusCandidate)) :
      IsUnit (1 - U.operator p * K t) := by
    rw [hK]
    exact screenedFactor_isUnit_of_positive_gap hm (cutoffTime_pos hr t) hc _ (U.operator_inner_symmetric p) (hGap t ht p)
  have hV (t : ℝ) (ht : t ∈ Metric.ball s δ) (p : Ω × (Fin n → UnitTorusCandidate)) : ‖W t p‖ ≤ D := by
    change ‖effectivePotential (K t) (U.operator p)‖ ≤ D
    rw [hK]
    refine ((effective_fields_norm_le hm (cutoffTime_pos hr t) hc _
      (U.operator_inner_symmetric p) (hGap t ht p)).1.trans ?_).trans hD₁
    exact add_le_add (U.operator_norm_le p) (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (U.operator_norm_le p) 2) (inv_nonneg.mpr hc.le))
  have hH (t : ℝ) (ht : t ∈ Metric.ball s δ) : ‖H t‖ ≤ D := by
    have ht' : t ≤ s + δ := by
      have h : |t - s| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using ht
      linarith only [(abs_lt.mp h).2]
    have hτ : τ t ≤ τ (s + δ) := mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith only [ht'])) (sq_nonneg r₀)
    have hHeat : ‖massiveHeat m (τ t) (cutoffTime_pos hr t)‖ ≤ 1 := by
      refine (massiveHeat_norm_le (cutoffTime_pos hr t)).trans ?_
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (cutoffTime_pos hr t).le) hm.le)
    have hτ₀ : 0 ≤ 2 * τ t := mul_nonneg (by norm_num) (cutoffTime_pos hr t).le
    change ‖(2 * τ t) • massiveHeat m (τ t) (cutoffTime_pos hr t)‖ ≤ D
    refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
    rw [Real.norm_of_nonneg hτ₀]
    exact ((mul_le_mul_of_nonneg_left hHeat hτ₀).trans
      (by rw [mul_one]; exact mul_le_mul_of_nonneg_left hτ (by norm_num))).trans hD₂
  have h := ordinary_tested_cumulant_derivative (I := Fin 1) (p := μ) hm hr hδ U.bound_nonneg hD
    U.operator U.operator_norm_le U.operator_measurable hUnit hV hH (fun _ ↦ f) (fun _ ↦ f)
  have hIntegral : HasDerivAt (fun t ↦ ∫ p, F t p ∂μ) (∫ p, J p ∂μ) s := by
    simpa only [uvOrderedCumulant_fin_one, Fin.sum_univ_one, Function.update_self] using h
  have hs : s ∈ Metric.ball s δ := Metric.mem_ball_self hδ
  have hFi (t : ℝ) (ht : t ∈ Metric.ball s δ) : Integrable (F t) μ := by
    have hVm := measurable_ordinaryEffectivePath_apply hm hr U.operator U.bound_nonneg U.operator_norm_le
      U.operator_measurable (hUnit t ht)
    refine (integrable_const (‖f‖ * D * ‖f‖)).mono' (measurable_kernelPair hVm f f).aestronglyMeasurable
      (Eventually.of_forall fun p ↦ (kernelPair_norm_le _ _ _).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hV t ht p) (norm_nonneg _)) (norm_nonneg _)))
  have hJi : Integrable J μ := by
    have hVm := measurable_ordinaryEffectivePath_apply hm hr U.operator U.bound_nonneg U.operator_norm_le
      U.operator_measurable (hUnit s hs)
    have hP (u : UnitTorusL2) : Measurable (fun p ↦ (V p * H s * V p) u) :=
      measurable_operator_apply_random V hVm ((H s).measurable.comp (hVm u))
    refine (integrable_const (‖f‖ * (D * ‖H s‖ * D) * ‖f‖)).mono' (measurable_kernelPair hP f f).aestronglyMeasurable ?_
    apply Eventually.of_forall
    intro p
    have hp : ‖V p * H s * V p‖ ≤ D * ‖H s‖ * D := (norm_mul_le _ _).trans
      (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hV s hs p) (norm_nonneg _)))
        (hV s hs p) (norm_nonneg _) (mul_nonneg hD (norm_nonneg _)))
    exact (kernelPair_norm_le _ _ _).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (norm_nonneg _)) (norm_nonneg _))
  have ha (t : ℝ) (ht : t ∈ Metric.ball s δ) : a t = τ t * (∫ p, F t p ∂μ).re := by
    change (∫ p, τ t * (F t p).re ∂μ) = _
    rw [integral_const_mul]
    exact congrArg (τ t * ·) (Complex.reCLM.integral_comp_comm (hFi t ht))
  have hReal := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hIntegral)
  have hFull := (hasDerivAt_cutoffTime r₀ s).mul hReal
  have hFull' := hFull.congr_of_eventuallyEq (by
    filter_upwards [Metric.isOpen_ball.mem_nhds hs] with t ht
    exact ha t ht)
  convert hFull' using 1
  rw [ha s hs]
  change 2 * (τ s * (∫ p, F s p ∂μ).re) + τ s * (∫ p, (J p).re ∂μ) =
    2 * τ s * (∫ p, F s p ∂μ).re + τ s * (∫ p, J p ∂μ).re
  rw [show (∫ p, (J p).re ∂μ) = (∫ p, J p ∂μ).re from Complex.reCLM.integral_comp_comm hJi]
  ring

end FixedMass
