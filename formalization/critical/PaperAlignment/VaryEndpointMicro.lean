import FixedMass.InitialMean

/-! Initial mass reading for any Green operator of norm at most the
microscopic time. This adapts the proof of FixedMass.InitialMean to
a non-identity kinetic matrix. The linear and clipped Gaussian terms
are unchanged. -/
noncomputable section
namespace Critical.VaryEndpoint.Micro
open Filter Function MeasureTheory PAM4D FixedMass ProbabilityTheory Set
open scoped ComplexConjugate ContinuousMap ENNReal FixedMass InnerProductSpace Topology
local instance endpointMicroFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

private theorem initialPotential_mul_time_le {B ε c C : ℝ} (hB : 0 ≤ B) (hε : 0 < ε)
    (hLocal : B * c ^ 2 ≤ 1 / 8) (hC : |C| * (c * ε) ^ 2 ≤ 1 / 8)
    (strength : ℝ) (noise : C(UnitTorus, ℂ)) :
    ‖initialEffectivePotential B strength ε C noise‖ * (c * ε) ^ 2 ≤ 1 / 4 := by
  calc
    _ ≤ (B / ε ^ 2 + |C|) * (c * ε) ^ 2 :=
      mul_le_mul_of_nonneg_right (initialEffectivePotential_norm_le hB strength C noise) (sq_nonneg _)
    _ = B * c ^ 2 + |C| * (c * ε) ^ 2 := by field_simp [hε.ne']; ring
    _ ≤ _ := by linarith

private theorem initialScreened_isUnit {B ε c C : ℝ} {K : UnitTorusOperator} (hk : ‖K‖ ≤ (c*ε)^2) (hB : 0 ≤ B)
    (hε : 0 < ε) (hLocal : B * c ^ 2 ≤ 1 / 8)
    (hC : |C| * (c * ε) ^ 2 ≤ 1 / 8) (strength : ℝ) (noise : C(UnitTorus, ℂ)) :
    IsUnit (1 - initialEffectivePotential B strength ε C noise *
      K) := by
  apply isUnit_one_sub_of_norm_lt_one
  calc
    _ ≤ ‖initialEffectivePotential B strength ε C noise‖ *
        ‖K‖ := norm_mul_le _ _
    _ ≤ ‖initialEffectivePotential B strength ε C noise‖ * (c * ε) ^ 2 :=
      mul_le_mul_of_nonneg_left hk (norm_nonneg _)
    _ ≤ 1 / 4 := initialPotential_mul_time_le hB hε hLocal hC strength noise
    _ < 1 := by norm_num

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

private theorem initialPotential_quadratic_bound {B ε c C : ℝ} {K : UnitTorusOperator} (hk : ‖K‖ ≤ (c*ε)^2) (hB : 0 ≤ B)
    (hε : 0 < ε) (hLocal : B * c ^ 2 ≤ 1 / 8)
    (hC : |C| * (c * ε) ^ 2 ≤ 1 / 8) (strength : ℝ) (noise : C(UnitTorus, ℂ)) :
    let τ := (c * ε) ^ 2
      let U := initialEffectivePotential B strength ε C noise
      |(⟪initialMeanTest, effectivePotential K U initialMeanTest⟫_ℂ).re -
      (⟪initialMeanTest, U initialMeanTest⟫_ℂ).re| ≤ (4 / 3) * τ * ‖U initialMeanTest‖ ^ 2 := by
  let τ := (c * ε) ^ 2
  let U := initialEffectivePotential B strength ε C noise
  let R := K * Ring.inverse (1 - U*K)
  let w := initialMeanTest
  have hInv : IsUnit (1 - U * K) := initialScreened_isUnit hk hB hε hLocal hC strength noise
  have hV : effectivePotential K U = U + U * R * U :=
    (screened_resolvent_algebra (Ring.mul_inverse_cancel _ hInv) (Ring.inverse_mul_cancel _ hInv)).2.2.2
  have hR : ‖R‖ ≤ (4 / 3) * τ := by
    have hh : ‖U * K‖ ≤ 1/4 :=
      (norm_mul_le U K).trans ((mul_le_mul_of_nonneg_left hk (norm_nonneg _)).trans
        (initialPotential_mul_time_le hB hε hLocal hC strength noise))
    have hr : R - R*(U*K) = K := by
      calc
        _ = R * (1-U*K) := by rw [mul_sub,mul_one]
        _ = K := by unfold R; rw [mul_assoc,Ring.inverse_mul_cancel _ hInv,mul_one]
    have hb := norm_add_le K (R * (U*K))
    rw [← sub_eq_iff_eq_add.mp hr] at hb
    have hu := (norm_mul_le R (U*K)).trans (mul_le_mul_of_nonneg_left hh (norm_nonneg _))
    dsimp only [τ] at *
    linarith only [hb,hk,hu]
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

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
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

private theorem continuous_initialEffective {B ε c C : ℝ} {K : UnitTorusOperator} (hk : ‖K‖ ≤ (c*ε)^2) (hB : 0 ≤ B)
    (hε : 0 < ε) (hLocal : B * c ^ 2 ≤ 1 / 8)
    (hC : |C| * (c * ε) ^ 2 ≤ 1 / 8) (strength : ℝ) :
    Continuous (fun noise : C(UnitTorus, ℂ) ↦
      effectivePotential (K)
        (initialEffectivePotential B strength ε C noise)) := by
  let U := initialEffectivePotential B strength ε C
  let Y (noise : C(UnitTorus, ℂ)) := 1 - U noise * K
  have hU : Continuous U := continuous_initialPotential B strength ε C
  have hY : Continuous Y := continuous_const.sub (hU.mul continuous_const)
  apply continuous_iff_continuousAt.mpr
  intro noise
  obtain ⟨u, hu⟩ := initialScreened_isUnit hk hB hε hLocal hC strength noise
  have hInv := NormedRing.inverse_continuousAt u
  change (↑u : UnitTorusOperator) = Y noise at hu
  rw [hu] at hInv
  exact (hInv.comp hY.continuousAt).mul hU.continuousAt

def mean (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (K : UnitTorusOperator) (B strength ε c C : ℝ) : ℝ :=
  let τ := (c * ε) ^ 2
  let U (ω : Ω) := initialEffectivePotential B strength ε C (φ.sample W ε ω)
  τ * ∫ ω, (⟪initialMeanTest, effectivePotential K (U ω) initialMeanTest⟫_ℂ).re ∂P

theorem mean_error (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {B strength ε c C : ℝ} {K : UnitTorusOperator} (hk : ‖K‖ ≤ (c*ε)^2) (hB : 0 ≤ B)
    (hε : 0 < ε) (hc : 0 < c) (hLocal : B * c ^ 2 ≤ 1 / 8)
    (hC : |C| * (c * ε) ^ 2 ≤ 1 / 8)
    (D : ℝ) (hTest : ∀ x : UnitTorus, ‖initialNoiseTest φ hε x‖ ≤ D / ε ^ 2) :
    |mean φ W K B strength ε c C + (c * ε) ^ 2 * C| ≤
      (4 / 3) * c ^ 4 * D ^ 2 * (coupling strength ε) ^ 2 +
        (4 / 3) * (((c * ε) ^ 2) * C) ^ 2 := by
  let τ := (c * ε) ^ 2
  have hτ : 0 < τ := sq_pos_of_pos (mul_pos hc hε)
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
  have hMeasV : Measurable V := (continuous_initialEffective hk hB hε hLocal hC strength).measurable.comp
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
    initialPotential_quadratic_bound hk hB hε hLocal hC strength _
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

end Critical.VaryEndpoint.Micro
