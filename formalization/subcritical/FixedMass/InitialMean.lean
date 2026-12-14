import FixedMass.InitialGap
import FixedMass.PhysicalInverseGaussian
import FixedMass.MarkedKernelForm
import PAM4D.TorusWardFirstMode

/-!
# Initial mean of the screened effective potential

The linear term is exactly the negative counterterm because the
pointwise truncation of the centered Gaussian is odd. The quadratic
term is bounded by the initial inverse norm and the second moment.
-/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped ComplexConjugate ContinuousMap ENNReal FixedMass InnerProductSpace Topology

noncomputable section

namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem initialPotential_mul_time_le {B ε c C : ℝ} (hB : 0 ≤ B) (hε : 0 < ε)
    (hLocal : B * c ^ 2 ≤ 1 / 8) (hC : |C| * (c * ε) ^ 2 ≤ 1 / 8)
    (strength : ℝ) (noise : C(UnitTorus, ℂ)) :
    ‖initialEffectivePotential B strength ε C noise‖ * (c * ε) ^ 2 ≤ 1 / 4 := by
  calc
    _ ≤ (B / ε ^ 2 + |C|) * (c * ε) ^ 2 :=
      mul_le_mul_of_nonneg_right (initialEffectivePotential_norm_le hB strength C noise) (sq_nonneg _)
    _ = B * c ^ 2 + |C| * (c * ε) ^ 2 := by field_simp [hε.ne']; ring
    _ ≤ _ := by linarith

private theorem initialScreened_isUnit {m B ε c C : ℝ} (hm : 0 < m) (hB : 0 ≤ B)
    (hε : 0 < ε) (hc : 0 < c) (hLocal : B * c ^ 2 ≤ 1 / 8)
    (hC : |C| * (c * ε) ^ 2 ≤ 1 / 8) (strength : ℝ) (noise : C(UnitTorus, ℂ)) :
    IsUnit (1 - initialEffectivePotential B strength ε C noise *
      cutoffGreen m ((c * ε) ^ 2) hm (sq_pos_of_pos (mul_pos hc hε))) := by
  apply isUnit_one_sub_of_norm_lt_one
  calc
    _ ≤ ‖initialEffectivePotential B strength ε C noise‖ *
        ‖cutoffGreen m ((c * ε) ^ 2) hm (sq_pos_of_pos (mul_pos hc hε))‖ := norm_mul_le _ _
    _ ≤ ‖initialEffectivePotential B strength ε C noise‖ * (c * ε) ^ 2 :=
      mul_le_mul_of_nonneg_left (cutoffGreen_norm_le hm _) (norm_nonneg _)
    _ ≤ 1 / 4 := initialPotential_mul_time_le hB hε hLocal hC strength noise
    _ < 1 := by norm_num

theorem microscopic_initial_inverse_norm_le {m B ε c C : ℝ} (hm : 0 < m) (hB : 0 ≤ B)
    (hε : 0 < ε) (hc : 0 < c) (hLocal : B * c ^ 2 ≤ 1 / 8)
    (hC : |C| * (c * ε) ^ 2 ≤ 1 / 8) (strength : ℝ) (noise : C(UnitTorus, ℂ)) :
    let τ := (c * ε) ^ 2
    let hτ := sq_pos_of_pos (mul_pos hc hε)
    ‖screenedInverse m τ hm hτ (initialEffectivePotential B strength ε C noise)‖ ≤ (4 / 3) * τ := by
  let τ := (c * ε) ^ 2
  have hτ : 0 < τ := sq_pos_of_pos (mul_pos hc hε)
  let U := initialEffectivePotential B strength ε C noise
  let R := screenedInverse m τ hm hτ U
  have hInverse := microscopic_initial_inverse hm hB hε hc hLocal hC strength noise
  change IsDomainInverse (screenedOperator m τ hm hτ U) R at hInverse
  change ‖R‖ ≤ (4 / 3) * τ
  apply ContinuousLinearMap.opNorm_le_bound R (by positivity)
  intro f
  by_cases hZero : R f = 0
  · rw [hZero, norm_zero]
    positivity
  have hPos : 0 < ‖R f‖ := norm_pos_iff.mpr hZero
  let u : UnitTorusDomain := ⟨R f, hInverse.inDomain f⟩
  have hGap := microscopic_initial_gap hm hB hε hc hLocal hC strength noise u
  change (3 / 4) * τ⁻¹ * ‖R f‖ ^ 2 ≤
    (⟪R f, screenedOperator m τ hm hτ U u⟫_ℂ).re at hGap
  rw [show screenedOperator m τ hm hτ U u = f from hInverse.apply_inverse f] at hGap
  have hEst := hGap.trans (re_inner_le_norm (𝕜 := ℂ) (R f) f)
  have hDiv : (3 / 4) * τ⁻¹ * ‖R f‖ ≤ ‖f‖ := by
    refine le_of_mul_le_mul_right ?_ hPos
    calc
      _ = (3 / 4) * τ⁻¹ * ‖R f‖ ^ 2 := by ring
      _ ≤ ‖R f‖ * ‖f‖ := hEst
      _ = _ := mul_comm _ _
  have hProd := mul_le_mul_of_nonneg_left hDiv (show 0 ≤ (4 / 3 : ℝ) * τ by positivity)
  have hCancel : (4 / 3 : ℝ) * τ * ((3 / 4) * τ⁻¹ * ‖R f‖) = ‖R f‖ := by
    field_simp [hτ.ne']
    ring
  rwa [hCancel] at hProd

private theorem realMultiplication_inner_left (F : C(UnitTorus, ℂ))
    (hReal : ∀ x, (F x).im = 0) (u v : UnitTorusL2) :
    ⟪u, torusMultiplication F v⟫_ℂ = ⟪torusMultiplication F u, v⟫_ℂ := by
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [torusMultiplication_coe F u, torusMultiplication_coe F v] with y hu hv
  simp only [hu, hv, RCLike.inner_apply', map_mul, Complex.conj_eq_iff_im.mpr (hReal y)]
  ring

private def initialMeanTest : UnitTorusL2 := torusOperatorMode 1 0

private theorem initialMeanTest_ae : ⇑initialMeanTest =ᵐ[(volume : Measure UnitTorus)] fun _ ↦ 1 := by
  simpa only [initialMeanTest, inv_one, one_pow, Complex.ofReal_one] using
    torusOperatorMode_zero_coe (L := 1)

private theorem initialScalarPotential_real (B strength ε C : ℝ) (noise : C(UnitTorus, ℂ))
    (x : UnitTorus) :
    ((clampedPotential B strength ε noise - ContinuousMap.const UnitTorus (C : ℂ)) x).im = 0 := by
  change (((_ : ℝ) : ℂ) - (C : ℂ)).im = 0
  simp [Complex.sub_im]

private theorem initialPotential_quadratic_bound {m B ε c C : ℝ} (hm : 0 < m) (hB : 0 ≤ B)
    (hε : 0 < ε) (hc : 0 < c) (hLocal : B * c ^ 2 ≤ 1 / 8)
    (hC : |C| * (c * ε) ^ 2 ≤ 1 / 8) (strength : ℝ) (noise : C(UnitTorus, ℂ)) :
    let τ := (c * ε) ^ 2
    let hτ := sq_pos_of_pos (mul_pos hc hε)
    let U := initialEffectivePotential B strength ε C noise
    let K := cutoffGreen m τ hm hτ
    |(⟪initialMeanTest, effectivePotential K U initialMeanTest⟫_ℂ).re -
      (⟪initialMeanTest, U initialMeanTest⟫_ℂ).re| ≤ (4 / 3) * τ * ‖U initialMeanTest‖ ^ 2 := by
  let τ := (c * ε) ^ 2
  have hτ : 0 < τ := sq_pos_of_pos (mul_pos hc hε)
  let U := initialEffectivePotential B strength ε C noise
  let K := cutoffGreen m τ hm hτ
  let R := screenedInverse m τ hm hτ U
  let w := initialMeanTest
  have hInv : IsUnit (1 - U * K) := initialScreened_isUnit hm hB hε hc hLocal hC strength noise
  have hV : effectivePotential K U = U + U * R * U :=
    (screened_resolvent_algebra (Ring.mul_inverse_cancel _ hInv) (Ring.inverse_mul_cancel _ hInv)).2.2.2
  have hR : ‖R‖ ≤ (4 / 3) * τ :=
    microscopic_initial_inverse_norm_le hm hB hε hc hLocal hC strength noise
  change |(⟪w, effectivePotential K U w⟫_ℂ).re - (⟪w, U w⟫_ℂ).re| ≤ _
  rw [hV, ContinuousLinearMap.add_apply, inner_add_right, Complex.add_re, add_sub_cancel_left]
  change |(⟪w, U (R (U w))⟫_ℂ).re| ≤ _
  have hSelf : ⟪w, U (R (U w))⟫_ℂ = ⟪U w, R (U w)⟫_ℂ :=
    realMultiplication_inner_left _ (initialScalarPotential_real B strength ε C noise) _ _
  rw [hSelf]
  calc
    _ ≤ ‖⟪U w, R (U w)⟫_ℂ‖ := Complex.abs_re_le_norm _
    _ ≤ ‖U w‖ * ‖R (U w)‖ := norm_inner_le_norm _ _
    _ ≤ ‖U w‖ * (((4 / 3) * τ) * ‖U w‖) :=
      mul_le_mul_of_nonneg_left ((R.le_opNorm _).trans
        (mul_le_mul_of_nonneg_right hR (norm_nonneg _))) (norm_nonneg _)
    _ = _ := by ring

private def initialClamp (B x : ℝ) : ℝ := max (-B) (min B x)

private theorem continuous_initialClamp (B : ℝ) : Continuous (initialClamp B) :=
  continuous_const.max (continuous_const.min continuous_id)

private theorem initialClamp_abs_le {B : ℝ} (hB : 0 ≤ B) (x : ℝ) :
    |initialClamp B x| ≤ B :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private theorem initialClamp_eq {B x : ℝ} (hx : |x| ≤ B) : initialClamp B x = x := by
  have h := abs_le.mp hx
  exact (congrArg (max (-B)) (min_eq_right h.2)).trans (max_eq_right h.1)

private theorem initialClamp_abs_le_input {B : ℝ} (hB : 0 ≤ B) (x : ℝ) :
    |initialClamp B x| ≤ |x| := by
  rcases le_or_gt |x| B with h | h
  · rw [initialClamp_eq h]
  · exact (initialClamp_abs_le hB x).trans h.le

private theorem initialClamp_neg {B : ℝ} (hB : 0 ≤ B) (x : ℝ) :
    initialClamp B (-x) = -initialClamp B x := by
  by_cases hx : |x| ≤ B
  · rw [initialClamp_eq hx, initialClamp_eq (by simpa only [abs_neg] using hx)]
  · have hx' := lt_of_not_ge hx
    have hZero : x ≠ 0 := by
      rintro rfl
      rw [abs_zero] at hx'
      exact (not_lt_of_ge hB hx')
    rcases lt_or_gt_of_ne hZero with h | h
    · have hR : B ≤ -x := by simpa only [abs_of_neg h] using hx'.le
      have hL : x ≤ -B := by linarith
      simp only [initialClamp, min_eq_left hR, min_eq_right (by linarith : x ≤ B),
        max_eq_left hL, max_eq_right (by linarith : -B ≤ B), neg_neg]
    · have hR : B ≤ x := by simpa [abs_of_pos h] using hx'.le
      have hL : -x ≤ -B := by linarith
      simp only [initialClamp, min_eq_left hR, min_eq_right (by linarith : -x ≤ B),
        max_eq_left hL, max_eq_right (by linarith : -B ≤ B)]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private theorem whiteNoise_eval_map_neg (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (f : RealTorusL2) : P.map (fun ω ↦ - W.evaluate f ω) = P.map (W.evaluate f) := by
  apply Measure.ext_of_charFun
  funext t
  rw [← testedCharacteristic_eq_charFun ((W.measurable_evaluate f).neg),
    ← testedCharacteristic_eq_charFun (W.measurable_evaluate f)]
  have h : testedCharacteristic P (fun ω ↦ -W.evaluate f ω) t =
      testedCharacteristic P (W.evaluate f) (-t) := by
    apply integral_congr_ae
    filter_upwards with ω
    rw [mul_neg, neg_mul]
  rw [h, W.testedCharacteristic_evaluate, W.testedCharacteristic_evaluate]
  simp [centeredGaussianChar]

private theorem whiteNoise_integral_initialClamp (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (f : RealTorusL2) (B g : ℝ) (hB : 0 ≤ B) :
    (∫ ω, initialClamp B (g * W.evaluate f ω) ∂P) = 0 := by
  let ψ := fun x ↦ initialClamp B (g * x)
  have hψ : Continuous ψ := (continuous_initialClamp B).comp (continuous_const.mul continuous_id)
  have h := whiteNoise_eval_map_neg W f
  have hEq : (∫ ω, ψ (W.evaluate f ω) ∂P) = -(∫ ω, ψ (W.evaluate f ω) ∂P) := by
    calc
      _ = ∫ x, ψ x ∂P.map (W.evaluate f) :=
        (integral_map (W.measurable_evaluate f).aemeasurable hψ.aestronglyMeasurable).symm
      _ = ∫ x, ψ x ∂P.map (fun ω ↦ -W.evaluate f ω) := by rw [h]
      _ = ∫ ω, ψ (-W.evaluate f ω) ∂P :=
        integral_map (W.measurable_evaluate f).neg.aemeasurable hψ.aestronglyMeasurable
      _ = _ := by
        rw [← integral_neg]
        apply integral_congr_ae
        filter_upwards with ω
        dsimp only [ψ]
        rw [mul_neg, initialClamp_neg hB]
  change (∫ ω, ψ (W.evaluate f ω) ∂P) = 0
  linarith only [hEq]

def initialClampedValue (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (B strength ε : ℝ) (ω : Ω) (x : UnitTorus) : ℝ :=
  (clampedPotential B strength ε (φ.sample W ε ω) x).re

def initialNoiseTest (φ : UnitTorusMollifier) {ε : ℝ} (hε : 0 < ε) (x : UnitTorus) :
    RealTorusL2 :=
  microscopicNoiseTest hε φ.radius_nonneg φ.smooth.continuous.measurable φ.support φ.bounded x

omit [IsProbabilityMeasure P] in
private theorem initialClampedValue_ae (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (B strength : ℝ) {ε : ℝ} (hε : 0 < ε) (x : UnitTorus) :
    (fun ω ↦ initialClampedValue φ W B strength ε ω x) =ᵐ[P]
      fun ω ↦ initialClamp (B / ε ^ 2)
        (coupling strength ε * W.evaluate (initialNoiseTest φ hε x) ω) := by
  filter_upwards [φ.sample_ae W hε x] with ω hω
  change _ = _ at hω
  simp [initialClampedValue, clampedPotential, initialClamp, initialNoiseTest, hω, neg_div]

omit [IsProbabilityMeasure P] in
theorem initialClampedValue_abs_le (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {B : ℝ} (hB : 0 ≤ B) (strength ε : ℝ) (ω : Ω) (x : UnitTorus) :
    |initialClampedValue φ W B strength ε ω x| ≤ B / ε ^ 2 := by
  change |max (-B / ε ^ 2) (min (B / ε ^ 2) _)| ≤ _
  rw [neg_div]
  exact initialClamp_abs_le (by positivity) _

omit [IsProbabilityMeasure P] in
theorem measurable_initialClampedValue (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) (B strength ε : ℝ) :
    Measurable (fun z : Ω × UnitTorus ↦ initialClampedValue φ W B strength ε z.1 z.2) := by
  have hEval : Continuous (fun z : C(UnitTorus, ℂ) × UnitTorus ↦ z.1 z.2) := continuous_eval
  have hSample : Measurable (fun z : Ω × UnitTorus ↦ φ.sample W ε z.1 z.2) :=
    hEval.measurable.comp
      (((φ.measurable_sample W ε).comp measurable_fst).prodMk measurable_snd)
  change Measurable (fun z : Ω × UnitTorus ↦
    max (-B / ε ^ 2) (min (B / ε ^ 2) (coupling strength ε * (φ.sample W ε z.1 z.2).re)))
  exact measurable_const.max (measurable_const.min
    (measurable_const.mul (Complex.continuous_re.measurable.comp hSample)))

theorem integral_initialClampedValue (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {B : ℝ} (hB : 0 ≤ B) (strength : ℝ) {ε : ℝ} (hε : 0 < ε) (x : UnitTorus) :
    (∫ ω, initialClampedValue φ W B strength ε ω x ∂P) = 0 := by
  rw [integral_congr_ae (initialClampedValue_ae φ W B strength hε x)]
  exact whiteNoise_integral_initialClamp W _ _ _ (by positivity)

omit [IsProbabilityMeasure P] in
theorem integral_sq_initialClampedValue_le (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {B : ℝ} (hB : 0 ≤ B) (strength : ℝ) {ε : ℝ} (hε : 0 < ε) (x : UnitTorus) :
    (∫ ω, initialClampedValue φ W B strength ε ω x ^ 2 ∂P) ≤
      (coupling strength ε) ^ 2 * ‖initialNoiseTest φ hε x‖ ^ 2 := by
  let g := coupling strength ε
  let f := initialNoiseTest φ hε x
  have hF : Integrable (fun ω ↦ W.evaluate f ω ^ 2) P := by
    simpa [sq_abs] using W.integrable_even_abs f 1
  have hEq : (∫ ω, W.evaluate f ω ^ 2 ∂P) = ‖f‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simpa [pow_two] using W.integral_noise_product f f
  rw [integral_congr_ae ((initialClampedValue_ae φ W B strength hε x).mono
    fun _ h ↦ congrArg (· ^ (2 : ℕ)) h)]
  let Y (ω : Ω) := initialClamp (B / ε ^ 2) (g * W.evaluate f ω)
  have hY : Measurable Y := (continuous_initialClamp _).measurable.comp
    (measurable_const.mul (W.measurable_evaluate f))
  have hUnclipped : Integrable (fun ω ↦ (g * W.evaluate f ω) ^ 2) P := by
    simpa only [mul_pow] using hF.const_mul (g ^ 2)
  have hBound (ω : Ω) : Y ω ^ 2 ≤ (g * W.evaluate f ω) ^ 2 :=
    (sq_le_sq.mpr (initialClamp_abs_le_input (by positivity) _))
  have hi : Integrable (fun ω ↦ Y ω ^ 2) P :=
    hUnclipped.mono' (hY.pow_const 2).aestronglyMeasurable
      (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact hBound ω)
  change (∫ ω, Y ω ^ 2 ∂P) ≤ g ^ 2 * ‖f‖ ^ 2
  calc
    _ ≤ ∫ ω, (g * W.evaluate f ω) ^ 2 ∂P := integral_mono hi hUnclipped hBound
    _ = _ := by simp_rw [mul_pow, integral_const_mul, hEq]

private theorem integrable_of_uniform_real_bound {S : Type*} [MeasurableSpace S]
    {μ : Measure S} [IsFiniteMeasure μ] {f : S → ℝ} (hf : Measurable f) {B : ℝ}
    (hBound : ∀ s, |f s| ≤ B) : Integrable f μ :=
  (integrable_const B).mono' hf.aestronglyMeasurable
    (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hBound x)

omit [IsProbabilityMeasure P] in
private theorem initialPotential_linear_diag (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) (B strength ε C : ℝ) (ω : Ω) :
    (⟪initialMeanTest, initialEffectivePotential B strength ε C (φ.sample W ε ω) initialMeanTest⟫_ℂ).re =
      ∫ x, initialClampedValue φ W B strength ε ω x - C := by
  let F := clampedPotential B strength ε (φ.sample W ε ω) - ContinuousMap.const UnitTorus (C : ℂ)
  have hF : Integrable (fun x ↦ F x) := F.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  change (torusOperatorKernelCoeff (torusMultiplication F) 0 0).re = _
  rw [torusOperatorKernelCoeff_zero_multiplication, inv_one, one_pow, Complex.ofReal_one, one_mul]
  exact (integral_re hF).symm

omit [IsProbabilityMeasure P] in
private theorem initialPotential_apply_test_norm_sq (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) (B strength ε C : ℝ) (ω : Ω) :
    ‖initialEffectivePotential B strength ε C (φ.sample W ε ω) initialMeanTest‖ ^ 2 =
      ∫ x, (initialClampedValue φ W B strength ε ω x - C) ^ 2 := by
  let F := clampedPotential B strength ε (φ.sample W ε ω) - ContinuousMap.const UnitTorus (C : ℂ)
  let u := torusMultiplication F initialMeanTest
  change ‖u‖ ^ 2 = _
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), MeasureTheory.L2.inner_def,
    ← integral_re (MeasureTheory.L2.integrable_inner u u)]
  apply integral_congr_ae
  filter_upwards [initialMeanTest_ae, torusMultiplication_coe F initialMeanTest] with x hx hU
  simp only [u, hU, hx, mul_one, RCLike.inner_apply']
  have hReal : (F x).im = 0 := initialScalarPotential_real B strength ε C (φ.sample W ε ω) x
  have hRe : (F x).re = initialClampedValue φ W B strength ε ω x - C := by
    simp [F, initialClampedValue, Complex.sub_re]
  simp [Complex.mul_re, hReal, hRe, pow_two]

private theorem integral_initialLinearDiag (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {B : ℝ} (hB : 0 ≤ B) (strength : ℝ) {ε : ℝ} (hε : 0 < ε) (C : ℝ) :
    (∫ ω, (⟪initialMeanTest,
      initialEffectivePotential B strength ε C (φ.sample W ε ω) initialMeanTest⟫_ℂ).re ∂P) = -C := by
  let Y (z : Ω × UnitTorus) := initialClampedValue φ W B strength ε z.1 z.2 - C
  have hY : Measurable Y := (measurable_initialClampedValue φ W B strength ε).sub measurable_const
  have hi : Integrable Y (P.prod (volume : Measure UnitTorus)) :=
    integrable_of_uniform_real_bound hY fun z ↦
      (abs_sub _ _).trans (add_le_add_right
        (initialClampedValue_abs_le φ W hB strength ε z.1 z.2) _)
  simp_rw [initialPotential_linear_diag]
  change (∫ ω, ∫ x, Y (ω, x) ∂volume ∂P) = _
  rw [integral_integral_swap hi]
  have hPoint (x : UnitTorus) : (∫ ω, Y (ω, x) ∂P) = -C := by
    have hClip : Integrable (fun ω ↦ initialClampedValue φ W B strength ε ω x) P :=
      integrable_of_uniform_real_bound ((measurable_initialClampedValue φ W B strength ε).comp
        (measurable_id.prodMk measurable_const))
        (fun ω ↦ initialClampedValue_abs_le φ W hB strength ε ω x)
    rw [show (∫ ω, Y (ω, x) ∂P) = ∫ ω, (initialClampedValue φ W B strength ε ω x - C) ∂P from rfl,
      integral_sub hClip (integrable_const C), integral_initialClampedValue φ W hB strength hε,
      integral_const, measureReal_univ_eq_one, one_smul, zero_sub]
  simp_rw [hPoint]
  simp [integral_const, Measure.real_def, torusVolume4]

private theorem integral_initialPotential_norm_sq_bound (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {B : ℝ} (hB : 0 ≤ B) (strength : ℝ) {ε : ℝ} (hε : 0 < ε) (C D : ℝ)
    (hTest : ∀ x : UnitTorus, ‖initialNoiseTest φ hε x‖ ≤ D / ε ^ 2) :
    (∫ ω, ‖initialEffectivePotential B strength ε C (φ.sample W ε ω) initialMeanTest‖ ^ 2 ∂P) ≤
      (coupling strength ε) ^ 2 * (D / ε ^ 2) ^ 2 + C ^ 2 := by
  let Y (z : Ω × UnitTorus) := initialClampedValue φ W B strength ε z.1 z.2
  have hY : Measurable Y := measurable_initialClampedValue φ W B strength ε
  have hBound (z : Ω × UnitTorus) : |Y z - C| ≤ B / ε ^ 2 + |C| :=
    (abs_sub _ _).trans (add_le_add_right (initialClampedValue_abs_le φ W hB strength ε z.1 z.2) _)
  have hM : 0 ≤ B / ε ^ 2 + |C| := by positivity
  have hCap : 0 ≤ B / ε ^ 2 := by positivity
  have hi : Integrable (fun z ↦ (Y z - C) ^ 2) (P.prod (volume : Measure UnitTorus)) := by
    refine integrable_of_uniform_real_bound ((hY.sub measurable_const).pow_const 2)
      (B := (B / ε ^ 2 + |C|) ^ 2) fun z ↦ ?_
    rw [abs_of_nonneg (sq_nonneg _)]
    exact sq_le_sq.mpr (by simpa only [abs_of_nonneg hM] using hBound z)
  simp_rw [initialPotential_apply_test_norm_sq]
  change (∫ ω, ∫ x, (Y (ω, x) - C) ^ 2 ∂volume ∂P) ≤ _
  rw [integral_integral_swap hi]
  have hPoint (x : UnitTorus) :
      (∫ ω, (Y (ω, x) - C) ^ 2 ∂P) ≤ (coupling strength ε) ^ 2 * (D / ε ^ 2) ^ 2 + C ^ 2 := by
    have hm : Measurable (fun ω ↦ Y (ω, x)) := hY.comp (measurable_id.prodMk measurable_const)
    have hY₁ : Integrable (fun ω ↦ Y (ω, x)) P :=
      integrable_of_uniform_real_bound hm (fun ω ↦ initialClampedValue_abs_le φ W hB strength ε ω x)
    have hY₂ : Integrable (fun ω ↦ Y (ω, x) ^ 2) P := by
      refine integrable_of_uniform_real_bound (hm.pow_const 2) (B := (B / ε ^ 2) ^ 2) fun ω ↦ ?_
      rw [abs_of_nonneg (sq_nonneg _)]
      exact sq_le_sq.mpr (by simpa only [abs_of_nonneg hCap] using
        initialClampedValue_abs_le φ W hB strength ε ω x)
    calc
      _ = ∫ ω, (Y (ω, x) ^ 2 - (2 * C) * Y (ω, x)) + C ^ 2 ∂P := by
        apply integral_congr_ae
        filter_upwards with ω
        ring
      _ = (∫ ω, Y (ω, x) ^ 2 ∂P) + C ^ 2 := by
        erw [integral_add (hY₂.sub (hY₁.const_mul (2 * C))) (integrable_const (C ^ 2)),
          integral_sub hY₂ (hY₁.const_mul _), integral_const_mul,
          show (∫ ω, Y (ω, x) ∂P) = 0 from integral_initialClampedValue φ W hB strength hε x,
          integral_const, measureReal_univ_eq_one, one_smul, mul_zero, sub_zero]
      _ ≤ _ := add_le_add_right ((integral_sq_initialClampedValue_le φ W hB strength hε x).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hTest x) 2) (sq_nonneg _))) _
  have hOuter := integral_mono hi.integral_prod_right (integrable_const _) hPoint
  simpa [integral_const, Measure.real_def, torusVolume4] using hOuter

private theorem continuous_initialPotential (B strength ε C : ℝ) :
    Continuous (initialEffectivePotential B strength ε C) := by
  let clip : C(ℂ, ℂ) :=
    ⟨fun z ↦ ((max (-B / ε ^ 2) (min (B / ε ^ 2)
      (coupling strength ε * z.re)) : ℝ) : ℂ),
     Complex.continuous_ofReal.comp (continuous_const.max (continuous_const.min
      (continuous_const.mul Complex.continuous_re)))⟩
  have hClip : Continuous (clampedPotential B strength ε) :=
    ContinuousMap.continuous_postcomp clip
  exact torusMultiplicationCLM.continuous.comp (hClip.sub continuous_const)

private theorem continuous_initialEffective {m B ε c C : ℝ} (hm : 0 < m) (hB : 0 ≤ B)
    (hε : 0 < ε) (hc : 0 < c) (hLocal : B * c ^ 2 ≤ 1 / 8)
    (hC : |C| * (c * ε) ^ 2 ≤ 1 / 8) (strength : ℝ) :
    Continuous (fun noise : C(UnitTorus, ℂ) ↦
      effectivePotential (cutoffGreen m ((c * ε) ^ 2) hm (sq_pos_of_pos (mul_pos hc hε)))
        (initialEffectivePotential B strength ε C noise)) := by
  let K := cutoffGreen m ((c * ε) ^ 2) hm (sq_pos_of_pos (mul_pos hc hε))
  let U := initialEffectivePotential B strength ε C
  let Y (noise : C(UnitTorus, ℂ)) := 1 - U noise * K
  have hU : Continuous U := continuous_initialPotential B strength ε C
  have hY : Continuous Y := continuous_const.sub (hU.mul continuous_const)
  apply continuous_iff_continuousAt.mpr
  intro noise
  obtain ⟨u, hu⟩ := initialScreened_isUnit hm hB hε hc hLocal hC strength noise
  have hInv := NormedRing.inverse_continuousAt u
  change (↑u : UnitTorusOperator) = Y noise at hu
  rw [hu] at hInv
  exact (hInv.comp hY.continuousAt).mul hU.continuousAt

/-- The literal initial mean (a_0) in the counterterm shooting problem. -/
def microscopicInitialMean (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (m B strength ε c C : ℝ) (hm : 0 < m) (hε : 0 < ε) (hc : 0 < c) : ℝ :=
  let τ := (c * ε) ^ 2
  let K := cutoffGreen m τ hm (sq_pos_of_pos (mul_pos hc hε))
  let U (ω : Ω) := initialEffectivePotential B strength ε C (φ.sample W ε ω)
  τ * ∫ ω, (⟪initialMeanTest, effectivePotential K (U ω) initialMeanTest⟫_ℂ).re ∂P

def microscopicInitialMarkedMean (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (m B strength ε c C : ℝ) (hm : 0 < m) (hε : 0 < ε) (hc : 0 < c) : ℝ :=
  let τ := (c * ε) ^ 2
  let K := cutoffGreen m τ hm (sq_pos_of_pos (mul_pos hc hε))
  let U (ω : Ω) := initialEffectivePotential B strength ε C (φ.sample W ε ω)
  ∫ ω, (⟪initialMeanTest, effectiveMarked K (U ω) initialMeanTest⟫_ℂ).re ∂P

/-- Initial mean error with explicit orders in the coupling and the
scaled counterterm. Here the deterministic mollifier norm bound is the
input to the second-moment calculation. -/
theorem microscopicInitialMean_error (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {m B strength ε c C : ℝ} (hm : 0 < m) (hB : 0 ≤ B)
    (hε : 0 < ε) (hc : 0 < c) (hLocal : B * c ^ 2 ≤ 1 / 8)
    (hC : |C| * (c * ε) ^ 2 ≤ 1 / 8)
    (D : ℝ) (hTest : ∀ x : UnitTorus, ‖initialNoiseTest φ hε x‖ ≤ D / ε ^ 2) :
    |microscopicInitialMean φ W m B strength ε c C hm hε hc + (c * ε) ^ 2 * C| ≤
      (4 / 3) * c ^ 4 * D ^ 2 * (coupling strength ε) ^ 2 +
        (4 / 3) * (((c * ε) ^ 2) * C) ^ 2 := by
  let τ := (c * ε) ^ 2
  have hτ : 0 < τ := sq_pos_of_pos (mul_pos hc hε)
  let K := cutoffGreen m τ hm hτ
  let U (ω : Ω) := initialEffectivePotential B strength ε C (φ.sample W ε ω)
  let V (ω : Ω) := effectivePotential K (U ω)
  let w := initialMeanTest
  let qU (ω : Ω) := (⟪w, U ω w⟫_ℂ).re
  let qV (ω : Ω) := (⟪w, V ω w⟫_ℂ).re
  let M := B / ε ^ 2 + |C|
  have hw : ‖w‖ = 1 := (torusOperatorMode_orthonormal 1).norm_eq_one 0
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hMeasU : Measurable U := (continuous_initialPotential B strength ε C).measurable.comp
    (φ.measurable_sample W ε)
  have hMeasV : Measurable V := (continuous_initialEffective hm hB hε hc hLocal hC strength).measurable.comp
    (φ.measurable_sample W ε)
  have hD₀ : Continuous (fun T : UnitTorusOperator ↦ (⟪w, T w⟫_ℂ).re) :=
    Complex.continuous_re.comp (continuous_const.inner (ContinuousLinearMap.apply ℂ UnitTorusL2 w).continuous)
  have hUW (ω : Ω) : ‖U ω w‖ ≤ M := by
    calc
      _ ≤ ‖U ω‖ * ‖w‖ := (U ω).le_opNorm w
      _ ≤ _ := by rw [hw, mul_one]; exact initialEffectivePotential_norm_le hB strength C _
  have hDiag (ω : Ω) : |qU ω| ≤ M := by
    exact (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm w _).trans
      (by rw [hw, one_mul]; exact hUW ω))
  have hQuad (ω : Ω) : |qV ω - qU ω| ≤ (4 / 3) * τ * ‖U ω w‖ ^ 2 :=
    initialPotential_quadratic_bound hm hB hε hc hLocal hC strength _
  have hiU : Integrable qU P :=
    integrable_of_uniform_real_bound (hD₀.measurable.comp hMeasU) hDiag
  have hiV : Integrable qV P := by
    refine integrable_of_uniform_real_bound (hD₀.measurable.comp hMeasV)
      (B := (4 / 3) * τ * M ^ 2 + M) fun ω ↦ ?_
    calc
      _ = |(qV ω - qU ω) + qU ω| := by rw [sub_add_cancel]
      _ ≤ |qV ω - qU ω| + |qU ω| := abs_add_le _ _
      _ ≤ _ := add_le_add ((hQuad ω).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (hUW ω) 2) (by positivity))) (hDiag ω)
  have hiNorm : Integrable (fun ω ↦ ‖U ω w‖ ^ 2) P := by
    have hNormDiag : Continuous (fun T : UnitTorusOperator ↦ ‖T w‖ ^ 2) :=
      (ContinuousLinearMap.apply ℂ UnitTorusL2 w).continuous.norm.pow _
    refine integrable_of_uniform_real_bound (hNormDiag.measurable.comp hMeasU) (B := M ^ 2) fun ω ↦ ?_
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hUW ω) 2
  have hMeanU : (∫ ω, qU ω ∂P) = -C := integral_initialLinearDiag φ W hB strength hε C
  have hQ : |∫ ω, (qV ω - qU ω) ∂P| ≤
      (4 / 3) * τ * ((coupling strength ε) ^ 2 * (D / ε ^ 2) ^ 2 + C ^ 2) := by
    calc
      _ ≤ ∫ ω, |qV ω - qU ω| ∂P := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (μ := P) (fun ω ↦ qV ω - qU ω)
      _ ≤ ∫ ω, (4 / 3) * τ * ‖U ω w‖ ^ 2 ∂P :=
        integral_mono (hiV.sub hiU).abs (hiNorm.const_mul _) hQuad
      _ = (4 / 3) * τ * ∫ ω, ‖U ω w‖ ^ 2 ∂P := integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (integral_initialPotential_norm_sq_bound φ W hB strength hε C D hTest) (by positivity)
  change |τ * (∫ ω, qV ω ∂P) + τ * C| ≤ _
  rw [show τ * (∫ ω, qV ω ∂P) + τ * C = τ * ∫ ω, (qV ω - qU ω) ∂P by
    rw [integral_sub hiV hiU, hMeanU]; ring, abs_mul, abs_of_nonneg hτ.le]
  refine (mul_le_mul_of_nonneg_left hQ hτ.le).trans_eq ?_
  dsimp only [τ]
  field_simp [hε.ne']
  ring

theorem UnitTorusMollifier.exists_initialNoiseTest_scale (φ : UnitTorusMollifier) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ ε (hε : 0 < ε), ε * (2 * (φ.radius + 3)) < 1 →
      ∀ x : UnitTorus, ‖initialNoiseTest φ hε x‖ ≤ D / ε ^ 2 := by
  obtain ⟨Lip, hLip₀, hLip⟩ := φ.exists_lipschitz_bound
  have hBound : 0 ≤ φ.bound := (abs_nonneg (φ.φ 0)).trans (φ.bounded 0)
  refine ⟨physicalNoiseScale φ.radius φ.bound Lip,
    (physicalNoiseScale_pos φ.radius_nonneg hBound hLip₀).le, fun ε hε hClear x ↦ ?_⟩
  have hClear' : 3 * ε + ε * φ.radius < (1 : ℝ) / 2 := by nlinarith only [hClear]
  obtain ⟨hNorm, _⟩ := physicalPeriodicNoiseTest_bounds (L := 1) le_rfl hε φ.radius_nonneg
    hBound hLip₀ hClear' φ.smooth.continuous.measurable φ.support φ.bounded hLip
  simpa only [torusProjection4_representative] using hNorm (torusRepresentative4 1 x)

private theorem integrable_norm_sq_apply_of_uniform_bound (P : Measure Ω) [IsFiniteMeasure P]
    (A : Ω → UnitTorusOperator) (hA : Measurable A) (f : UnitTorusL2) {D : ℝ}
    (hBound : ∀ ω, ‖A ω f‖ ≤ D) : Integrable (fun ω ↦ ‖A ω f‖^2) P := by
  have hC : Continuous (fun T : UnitTorusOperator ↦ ‖T f‖^2) :=
    ((ContinuousLinearMap.apply ℂ UnitTorusL2 f).continuous.norm).pow 2
  apply integrable_of_uniform_real_bound (hC.measurable.comp hA) (B := D^2)
  intro ω
  rw [abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (hBound ω) 2

set_option maxHeartbeats 1500000 in
theorem microscopicInitialMarkedMean_error (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {m B strength ε c C : ℝ} (hm : 0 < m) (hB : 0 ≤ B)
    (hε : 0 < ε) (hc : 0 < c) (hLocal : B * c ^ 2 ≤ 1 / 8)
    (hC : |C| * (c * ε) ^ 2 ≤ 1 / 8)
    (D : ℝ) (hTest : ∀ x : UnitTorus, ‖initialNoiseTest φ hε x‖ ≤ D / ε ^ 2) :
    let τ := (c * ε) ^ 2
    |microscopicInitialMarkedMean φ W m B strength ε c C hm hε hc - 1| ≤
      2 * |τ * C| + 5 * (c ^ 4 * D ^ 2 * (coupling strength ε) ^ 2 + (τ * C)^2) := by
  intro τ
  let hτ : 0 < τ := sq_pos_of_pos (mul_pos hc hε)
  let K := cutoffGreen m τ hm hτ
  let U (ω : Ω) := initialEffectivePotential B strength ε C (φ.sample W ε ω)
  let V (ω : Ω) := effectivePotential K (U ω)
  let R (ω : Ω) := screenedInverse m τ hm hτ (U ω)
  let w := initialMeanTest
  let qV (ω : Ω) := (⟪w, V ω w⟫_ℂ).re
  let v (ω : Ω) := K (V ω w)
  let k := cutoffGreenSymbol τ (massiveFrequency m 0)
  let M := B / ε ^ 2 + |C|
  have hw : ‖w‖ = 1 := (torusOperatorMode_orthonormal 1).norm_eq_one 0
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hk : 0 ≤ k := (cutoffGreenSymbol_pos hτ (massiveFrequency_pos hm 0)).le
  have hkτ : k ≤ τ := cutoffGreenSymbol_le_time (massiveFrequency_pos hm 0)
  have hU (ω : Ω) : ‖U ω‖ ≤ M := initialEffectivePotential_norm_le hB strength C _
  have hUm : Measurable U := (continuous_initialPotential B strength ε C).measurable.comp (φ.measurable_sample W ε)
  have hVm : Measurable V := (continuous_initialEffective hm hB hε hc hLocal hC strength).measurable.comp (φ.measurable_sample W ε)
  have hR (ω : Ω) : ‖R ω‖ ≤ (4/3)*τ := microscopic_initial_inverse_norm_le hm hB hε hc hLocal hC strength _
  have hInv (ω : Ω) : IsUnit (1 - U ω * K) := initialScreened_isUnit hm hB hε hc hLocal hC strength _
  have hv (ω : Ω) : v ω = R ω (U ω w) := rfl
  have hvBound (ω : Ω) : ‖v ω‖ ≤ (4 / 3) * τ * ‖U ω w‖ := by
    rw [hv]
    exact ((R ω).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hR ω) (norm_nonneg _))
  have hQ (ω : Ω) : (⟪w,v ω⟫_ℂ).re = k * qV ω := by
    let e := torusOperatorFourierBasis 1
    have h := cutoffGreen_repr hm hτ (V ω w) 0
    change e.repr (v ω) 0 = (k : ℂ) * e.repr (V ω w) 0 at h
    rw [e.repr_apply_apply,e.repr_apply_apply] at h
    have h' := congrArg Complex.re h
    simpa only [k,qV,w,initialMeanTest,e,torusOperatorFourierBasis_apply,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero] using h'
  have hJ (ω : Ω) : (⟪w,effectiveMarked K (U ω) w⟫_ℂ).re = 1 + 2*k*qV ω + ‖v ω‖^2 := by
    have hU' (f g : UnitTorusL2) : ⟪U ω f,g⟫_ℂ = ⟪f,U ω g⟫_ℂ :=
      (realMultiplication_inner_left _ (initialScalarPotential_real B strength ε C (φ.sample W ε ω)) f g).symm
    rw [effectiveMarked_inner_eq_solution_inner hm hτ (hInv ω) hU']
    change (⟪w + R ω (U ω w),w + R ω (U ω w)⟫_ℂ).re = _
    rw [← hv,inner_add_left,inner_add_right,inner_add_right,Complex.add_re,Complex.add_re,Complex.add_re]
    have hSym : (⟪v ω,w⟫_ℂ).re = (⟪w,v ω⟫_ℂ).re := by
      rw [← inner_conj_symm (v ω) w,Complex.conj_re]
    have h₁ : (⟪w,w⟫_ℂ).re = 1 := by
      simpa only [hw,one_pow] using (inner_self_eq_norm_sq (𝕜 := ℂ) w)
    have h₂ : (⟪v ω,v ω⟫_ℂ).re = ‖v ω‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
    rw [h₁,h₂,hSym,hQ]
    ring
  have hEval := (ContinuousLinearMap.apply ℂ UnitTorusL2 w).continuous
  have hmV : Measurable qV := (Complex.continuous_re.comp (continuous_const.inner hEval)).measurable.comp hVm
  have hWb (ω : Ω) : ‖U ω w‖ ≤ M := by
    simpa only [hw,mul_one] using (((U ω).le_opNorm w).trans (mul_le_mul_of_nonneg_right (hU ω) (norm_nonneg _)))
  have hVb (ω : Ω) : |qV ω| ≤ M + (4/3)*τ*M^2 := by
    have h := initialPotential_quadratic_bound hm hB hε hc hLocal hC strength (φ.sample W ε ω)
    have hW := hWb ω
    have hLin : |(⟪w,U ω w⟫_ℂ).re| ≤ M := (Complex.abs_re_le_norm _).trans
      ((norm_inner_le_norm _ _).trans (by simpa only [hw,one_mul] using hW))
    exact (by have hT := abs_add_le (qV ω - (⟪w,U ω w⟫_ℂ).re) (⟪w,U ω w⟫_ℂ).re
              rw [sub_add_cancel] at hT
              exact hT.trans ((add_le_add (h.trans (mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (norm_nonneg _) hW _) (by positivity))) hLin).trans_eq (add_comm _ _)))
  have hiV : Integrable qV P := integrable_of_uniform_real_bound (μ := P) hmV hVb
  have hiU : Integrable (fun ω ↦ ‖U ω w‖ ^ 2) P := integrable_norm_sq_apply_of_uniform_bound P U hUm w hWb
  have hMK : Continuous (fun T : UnitTorusOperator ↦ K * T) := continuous_const.mul continuous_id
  have hMul : Measurable (fun ω ↦ K * V ω) := hMK.measurable.comp hVm
  have hvb (ω : Ω) : ‖(K * V ω) w‖ ≤ (4/3)*τ*M :=
    (hvBound ω).trans (mul_le_mul_of_nonneg_left (hWb ω) (by positivity))
  have hiV₂ : Integrable (fun ω ↦ ‖v ω‖^2) P := integrable_norm_sq_apply_of_uniform_bound P _ hMul w hvb
  have hMoment : (∫ ω, ‖v ω‖ ^ 2 ∂P) ≤ (16/9) * (c^4 * D^2 * (coupling strength ε)^2 + (τ*C)^2) := by
    have hP (ω : Ω) : ‖v ω‖ ^ 2 ≤ ((4/3)*τ)^2 * ‖U ω w‖ ^ 2 := by
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (hvBound ω) 2
    have h := integral_mono hiV₂ (hiU.const_mul _) hP
    rw [integral_const_mul] at h
    refine (h.trans (mul_le_mul_of_nonneg_left
      (integral_initialPotential_norm_sq_bound φ W hB strength hε C D hTest) (sq_nonneg _))).trans_eq ?_
    dsimp only [τ]
    field_simp [hε.ne']
    ring
  have hNonneg : 0 ≤ ∫ ω, ‖v ω‖ ^ 2 ∂P := integral_nonneg (fun _ ↦ sq_nonneg _)
  let E := c^4 * D^2 * (coupling strength ε)^2 + (τ*C)^2
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hMean : |τ * (∫ ω, qV ω ∂P)| ≤ |τ*C| + (4/3)*E := by
    have hA : |τ * (∫ ω, qV ω ∂P) + τ*C| ≤ (4/3)*c^4*D^2*(coupling strength ε)^2 + (4/3)*(τ*C)^2 :=
      microscopicInitialMean_error φ W hm hB hε hc hLocal hC D hTest
    have h := abs_sub (τ * (∫ ω, qV ω ∂P) + τ*C) (τ*C)
    rw [add_sub_cancel_right] at h
    refine (h.trans (add_le_add_right hA _)).trans_eq ?_
    dsimp only [E]
    ring
  change |(∫ ω, (⟪w,effectiveMarked K (U ω) w⟫_ℂ).re ∂P) - 1| ≤ 2*|τ*C| + 5*E
  simp_rw [hJ]
  have hI₁ : Integrable (fun ω ↦ 2*k*qV ω) P := hiV.const_mul _
  have hI₂ : Integrable (fun ω ↦ 1 + 2*k*qV ω) P := (integrable_const (1 : ℝ)).add hI₁
  rw [integral_add hI₂ hiV₂,integral_add (integrable_const (1 : ℝ)) hI₁,
    integral_const,measureReal_univ_eq_one,one_smul,
    integral_const_mul,add_assoc,add_sub_cancel_left]
  calc
    _ ≤ 2*k * |∫ ω, qV ω ∂P| + ∫ ω, ‖v ω‖^2 ∂P := by
      have h := abs_add_le (2*k * (∫ ω, qV ω ∂P)) (∫ ω, ‖v ω‖^2 ∂P)
      rw [abs_of_nonneg hNonneg, abs_mul, abs_of_nonneg (show 0 ≤ 2*k by positivity)] at h
      exact h
    _ ≤ 2 * |τ * (∫ ω, qV ω ∂P)| + (16/9)*E := by
      rw [abs_mul,abs_of_nonneg hτ.le]
      exact add_le_add (by nlinarith only [mul_le_mul_of_nonneg_right hkτ (abs_nonneg (∫ ω, qV ω ∂P))])
        (by simpa only [E] using hMoment)
    _ ≤ 2 * (|τ*C| + (4/3)*E) + (16/9)*E :=
      add_le_add_right (mul_le_mul_of_nonneg_left hMean (by norm_num)) _
    _ ≤ _ := by
      rw [show 2 * (|τ*C| + (4/3)*E) + (16/9)*E = 2*|τ*C|+(40/9)*E by ring]
      exact add_le_add_left (mul_le_mul_of_nonneg_right (by norm_num) hE) _

private theorem initialMean_coupling_tendsto_zero (strength : ℝ) :
    Tendsto (coupling strength) cutoffFilter (𝓝 0) := by
  have hL : Tendsto (fun ε : ℝ ↦ -Real.log ε) cutoffFilter atTop :=
    tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have hRoot : Tendsto (fun ε : ℝ ↦ Real.sqrt (-Real.log ε)) cutoffFilter atTop := by
    refine tendsto_atTop.2 fun R ↦ ?_
    filter_upwards [hL.eventually_ge_atTop ((max 0 R)^2)] with ε he
    exact (le_max_right 0 R).trans
      ((Real.sqrt_sq (le_max_left 0 R)).symm.le.trans (Real.sqrt_le_sqrt he))
  change Tendsto (fun ε : ℝ ↦ coupling strength ε) cutoffFilter (𝓝 0)
  simpa only [coupling, logCutoff, one_div, one_mul, Real.log_inv, Function.comp_apply,
    div_eq_mul_inv, mul_zero] using (tendsto_inv_atTop_zero.comp hRoot).const_mul strength

/-- For sufficiently small cutoffs, the two initial values at the
counterterm endpoints lie strictly on opposite sides of the shooting band. -/
theorem microscopicInitialMean_eventually_endpoint_signs (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {m B strength c A₁ : ℝ} (hm : 0 < m) (hB : 0 ≤ B)
    (hstrength : 0 < strength) (hc : 0 < c) (hLocal : B * c ^ 2 ≤ 1 / 8) (hA₁ : 0 ≤ A₁) :
    ∃ Cstar : ℝ, 0 < Cstar ∧ ∀ᶠ ε in cutoffFilter,
      ∃ hε : 0 < ε,
        let τ := (c * ε) ^ 2
        let g := coupling strength ε
        let Cmin := -(Cstar * g ^ 2) / τ
        let Cmax := Cstar * g ^ 2 / τ
        |Cmin| * τ ≤ 1 / 8 ∧ |Cmax| * τ ≤ 1 / 8 ∧
        A₁ * g ^ 2 < microscopicInitialMean φ W m B strength ε c Cmin hm hε hc ∧
        microscopicInitialMean φ W m B strength ε c Cmax hm hε hc < -(A₁ * g ^ 2) := by
  obtain ⟨D, _, hTest⟩ := φ.exists_initialNoiseTest_scale
  let K := (4 / 3 : ℝ) * c ^ 4 * D ^ 2
  let Cstar := A₁ + K + 1
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hCstar : 0 < Cstar := by dsimp only [Cstar]; linarith
  let Q := (4 / 3 : ℝ) * Cstar ^ 2
  have hQ : 0 < Q := by dsimp only [Q]; positivity
  have hG : Tendsto (fun ε ↦ (coupling strength ε) ^ 2) cutoffFilter (𝓝 0) := by
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0)] using
      (initialMean_coupling_tendsto_zero strength).pow 2
  have hSmall : ∀ᶠ ε in cutoffFilter,
      (coupling strength ε) ^ 2 < min ((1 / 8) / Cstar) ((1 / 2) / Q) :=
    hG.eventually (Iio_mem_nhds (lt_min (div_pos (by norm_num) hCstar) (div_pos (by norm_num) hQ)))
  refine ⟨Cstar, hCstar, ?_⟩
  filter_upwards [physicalPeriodicNoise_cutoff_eventually φ.radius_nonneg, hSmall] with ε hCut he
  obtain ⟨hε, _, hClear⟩ := hCut
  have hε₁ : ε < 1 := (le_mul_of_one_le_right hε.le
    (by linarith only [φ.radius_nonneg] : 1 ≤ 2 * (φ.radius + 3))).trans_lt hClear
  let τ := (c * ε) ^ 2
  let g := coupling strength ε
  let Cmin := -(Cstar * g ^ 2) / τ
  let Cmax := Cstar * g ^ 2 / τ
  have hτ : 0 < τ := sq_pos_of_pos (mul_pos hc hε)
  have hg : 0 < g ^ 2 := sq_pos_of_ne_zero (coupling_ne_zero_of_unit_cutoff hstrength hε hε₁)
  have hSmall₁ : Cstar * g ^ 2 ≤ 1 / 8 :=
    (mul_comm Cstar (g ^ 2)) ▸ (lt_div_iff₀ hCstar).mp (lt_min_iff.mp he).1 |>.le
  have hSmall₂ : Q * g ^ 2 ≤ 1 / 2 :=
    (mul_comm Q (g ^ 2)) ▸ (lt_div_iff₀ hQ).mp (lt_min_iff.mp he).2 |>.le
  have hMax : τ * Cmax = Cstar * g ^ 2 := by
    rw [mul_comm τ, show Cmax = Cstar * g ^ 2 / τ from rfl, div_mul_cancel₀ _ hτ.ne']
  have hMin : τ * Cmin = -(Cstar * g ^ 2) := by
    rw [mul_comm τ, show Cmin = -(Cstar * g ^ 2) / τ from rfl, div_mul_cancel₀ _ hτ.ne']
  have hBoundMax : |Cmax| * τ ≤ 1 / 8 := by
    rw [abs_of_nonneg (by dsimp only [Cmax]; positivity), mul_comm, hMax]
    exact hSmall₁
  have hBoundMin : |Cmin| * τ ≤ 1 / 8 := by
    have h : Cmin = -Cmax := by dsimp only [Cmin, Cmax]; rw [neg_div]
    rw [h, abs_neg]
    exact hBoundMax
  have hQuad : (4 / 3 : ℝ) * (Cstar * g ^ 2) ^ 2 ≤ (1 / 2) * g ^ 2 := by
    calc
      _ = (Q * g ^ 2) * g ^ 2 := by dsimp only [Q]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hSmall₂ hg.le
  have eMin := microscopicInitialMean_error φ W (strength := strength)
    hm hB hε hc hLocal hBoundMin D (hTest ε hε hClear)
  have eMax := microscopicInitialMean_error φ W (strength := strength)
    hm hB hε hc hLocal hBoundMax D (hTest ε hε hClear)
  change |microscopicInitialMean φ W m B strength ε c Cmin hm hε hc + τ * Cmin| ≤
    K * g ^ 2 + (4 / 3) * (τ * Cmin) ^ 2 at eMin
  change |microscopicInitialMean φ W m B strength ε c Cmax hm hε hc + τ * Cmax| ≤
    K * g ^ 2 + (4 / 3) * (τ * Cmax) ^ 2 at eMax
  rw [hMin, neg_sq] at eMin
  rw [hMax] at eMax
  let aMin := microscopicInitialMean φ W m B strength ε c Cmin hm hε hc
  let aMax := microscopicInitialMean φ W m B strength ε c Cmax hm hε hc
  have hPM : Cstar * g ^ 2 = A₁ * g ^ 2 + K * g ^ 2 + g ^ 2 := by
    dsimp only [Cstar]
    ring
  have hmin : -(K * g ^ 2 + (1 / 2) * g ^ 2) ≤ aMin - Cstar * g ^ 2 := by
    simpa only [sub_eq_add_neg] using (abs_le.mp (eMin.trans (add_le_add_left hQuad _))).1
  have hmax : aMax + Cstar * g ^ 2 ≤ K * g ^ 2 + (1 / 2) * g ^ 2 :=
    (abs_le.mp (eMax.trans (add_le_add_left hQuad _))).2
  exact ⟨hε, hBoundMin, hBoundMax, by linarith only [hmin, hPM, hg], by linarith only [hmax, hPM, hg]⟩

end FixedMass
