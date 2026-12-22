import Critical.AlarmMassClip

/-! Initial diagonal identities adapted from the private calculations
in FixedMass.InitialMean. Only the two one-point Gaussian estimates
are needed here. There is no restriction on the kinetic matrix. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed
open scoped FixedMass InnerProductSpace ComplexConjugate ContinuousMap
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 470000

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private theorem unit_ae : ⇑unitVector =ᵐ[(volume : Measure UnitTorus)] fun _ => (1 : ℂ) := by
  simpa only [unitVector,inv_one,one_pow,Complex.ofReal_one] using
    torusOperatorMode_zero_coe (L := 1)

private theorem integrable_of_uniform_real_bound {S : Type*} [MeasurableSpace S]
    {μ : Measure S} [IsFiniteMeasure μ] {f : S → ℝ} (hf : Measurable f) {B : ℝ}
    (hBound : ∀ s, |f s| ≤ B) : Integrable f μ :=
  (integrable_const B).mono' hf.aestronglyMeasurable
    (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hBound x)

omit [IsProbabilityMeasure P] in
private theorem initialPotential_linear_diag (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) (B strength ε C : ℝ) (ω : Ω) :
    (⟪unitVector, initialEffectivePotential B strength ε C (φ.sample W ε ω) unitVector⟫_ℂ).re =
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
    ‖initialEffectivePotential B strength ε C (φ.sample W ε ω) unitVector‖ ^ 2 =
      ∫ x, (initialClampedValue φ W B strength ε ω x - C) ^ 2 := by
  let F := clampedPotential B strength ε (φ.sample W ε ω) - ContinuousMap.const UnitTorus (C : ℂ)
  let u := torusMultiplication F unitVector
  change ‖u‖ ^ 2 = _
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), MeasureTheory.L2.inner_def,
    ← integral_re (MeasureTheory.L2.integrable_inner u u)]
  apply integral_congr_ae
  filter_upwards [unit_ae, torusMultiplication_coe F unitVector] with x hx hU
  simp only [u, hU, hx, mul_one, RCLike.inner_apply']
  have hReal : (F x).im = 0 := by
    simp [F,Complex.sub_im,clampedPotential]
  have hRe : (F x).re = initialClampedValue φ W B strength ε ω x - C := by
    simp [F, initialClampedValue, Complex.sub_re]
  simp [Complex.mul_re, hReal, hRe, pow_two]

theorem integral_initialLinearDiag (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {B : ℝ} (hB : 0 ≤ B) (strength : ℝ) {ε : ℝ} (hε : 0 < ε) (C : ℝ) :
    (∫ ω, (⟪unitVector,
      initialEffectivePotential B strength ε C (φ.sample W ε ω) unitVector⟫_ℂ).re ∂P) = -C := by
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

theorem integral_initialPotential_norm_sq_bound (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {B : ℝ} (hB : 0 ≤ B) (strength : ℝ) {ε : ℝ} (hε : 0 < ε) (C D : ℝ)
    (hTest : ∀ x : UnitTorus, ‖initialNoiseTest φ hε x‖ ≤ D / ε ^ 2) :
    (∫ ω, ‖initialEffectivePotential B strength ε C (φ.sample W ε ω) unitVector‖ ^ 2 ∂P) ≤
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

end Critical.Shield.Alarm.Mass
