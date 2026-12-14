import FixedMass.ScreenedInverse
import FixedMass.PhysicalInverseLocalMultiplication
import FixedMass.LogScaleFlow
import Mathlib.MeasureTheory.Integral.Prod

/-! Multiplication by a bounded measurable real potential on the
unit torus. Screening potentials include indicators of moving sets. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace Topology FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
scoped instance unitTorusL2Measurable : MeasurableSpace UnitTorusL2 := borel _
scoped instance unitTorusL2Borel : BorelSpace UnitTorusL2 := ⟨rfl⟩

theorem boundedTorusMultiplication_norm_le {a : UnitTorus → ℂ}
    (ha : AEStronglyMeasurable a (volume : Measure UnitTorus))
    {B : ℝ} (hB : 0 ≤ B) (hBound : ∀ᵐ x ∂(volume : Measure UnitTorus), ‖a x‖ ≤ B) :
    ‖boundedTorusMultiplication ha hBound‖ ≤ B := by
  apply ContinuousLinearMap.opNorm_le_bound _ hB
  intro u
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [boundedTorusMultiplication_coe ha hBound u, hBound] with x hx hBx
  rw [hx, norm_mul]
  exact mul_le_mul_of_nonneg_right hBx (norm_nonneg _)

private theorem measurable_boundedTorusMultiplication_inner {Ω : Type*} [MeasurableSpace Ω]
    (a : Ω × UnitTorus → ℂ) (ha : Measurable a) {B : ℝ} (hB : ∀ z, ‖a z‖ ≤ B)
    (u v : UnitTorusL2) :
    Measurable (fun ω ↦ ⟪v, boundedTorusMultiplication
      (ha.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (Eventually.of_forall (fun x ↦ hB (ω, x))) u⟫_ℂ) := by
  let g (z : Ω × UnitTorus) : ℂ := ⟪v z.2, a z * u z.2⟫_ℂ
  have hg : Measurable g :=
    (continuous_fst.inner continuous_snd : Continuous
      (fun z : ℂ × ℂ ↦ ⟪z.1, z.2⟫_ℂ)).measurable.comp
      (((Lp.stronglyMeasurable v).measurable.comp measurable_snd).prodMk
        (ha.mul ((Lp.stronglyMeasurable u).measurable.comp measurable_snd)))
  have hInt : Measurable (fun ω ↦ ∫ x, g (ω, x) ∂(volume : Measure UnitTorus)) :=
    (hg.stronglyMeasurable.integral_prod_right').measurable
  convert hInt using 1
  funext ω
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [boundedTorusMultiplication_coe
    (ha.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    (Eventually.of_forall (fun x ↦ hB (ω, x))) u] with x hx
  rw [hx]
  rfl

theorem measurable_boundedTorusMultiplication_apply {Ω : Type*} [MeasurableSpace Ω]
    (a : Ω × UnitTorus → ℂ) (ha : Measurable a) {B : ℝ} (hB : ∀ z, ‖a z‖ ≤ B)
    (u : UnitTorusL2) :
    Measurable (fun ω ↦ boundedTorusMultiplication
      (ha.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (Eventually.of_forall (fun x ↦ hB (ω, x))) u) := by
  let v (ω : Ω) : UnitTorusL2 := boundedTorusMultiplication
    (ha.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    (Eventually.of_forall (fun x ↦ hB (ω, x))) u
  let e := torusOperatorFourierBasis 1
  let P (s : Finset (Grid 4)) (ω : Ω) : UnitTorusL2 := ∑ k ∈ s, ⟪e k, v ω⟫_ℂ • e k
  have hP (s : Finset (Grid 4)) : Measurable (P s) := by
    let F (c : Grid 4 → ℂ) : UnitTorusL2 := ∑ k ∈ s, c k • e k
    have hF : Continuous F :=
      continuous_finset_sum s (fun k _ ↦ (continuous_apply k).smul continuous_const)
    exact hF.measurable.comp <| measurable_pi_lambda _ fun k ↦
      measurable_boundedTorusMultiplication_inner a ha hB u (e k)
  apply measurable_of_tendsto_metrizable' (f := P) atTop hP
  rw [tendsto_pi_nhds]
  intro ω
  have h := (e.hasSum_repr (v ω))
  simpa only [HasSum, HilbertBasis.repr_apply_apply, P] using h

/-- Uniformly bounded strongly measurable operator sections can be
composed with the compact bare Green operator in the operator-norm
Borel structure. The multiplier itself can have moving jump sets. -/
theorem measurable_mul_bareGreen_of_apply {Ω : Type*} [MeasurableSpace Ω]
    (U : Ω → UnitTorusOperator) {B : ℝ} (hB : 0 ≤ B) (hU : ∀ ω, ‖U ω‖ ≤ B)
    (hApply : ∀ u, Measurable (fun ω ↦ U ω u))
    (m : ℝ) (hm : 0 < m) :
    Measurable (fun ω ↦ U ω * bareGreen m hm) := by
  have hCut (n : ℕ) : Measurable (fun ω ↦ U ω * bareGreenCutoff m n) := by
    have hEq : (fun ω ↦ U ω * bareGreenCutoff m n) = fun ω ↦
        ∑ k ∈ frequencyCutoff n, torusFreeResolventSymbol 1 (m : ℂ) k •
          (innerSL ℂ (torusOperatorMode 1 k)).smulRight (U ω (torusOperatorMode 1 k)) := by
      funext ω
      ext u : 1
      simp [bareGreenCutoff, ContinuousLinearMap.mul_apply, ContinuousLinearMap.sum_apply,
        ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply, smul_smul]
    rw [hEq]
    let M (k : Grid 4) :=
      ContinuousLinearMap.smulRightL ℂ UnitTorusL2 UnitTorusL2 (innerSL ℂ (torusOperatorMode 1 k))
    let F (v : Grid 4 → UnitTorusL2) : UnitTorusOperator :=
      ∑ k ∈ frequencyCutoff n, torusFreeResolventSymbol 1 (m : ℂ) k • M k (v k)
    have hF : Continuous F := continuous_finset_sum _ (fun k _ ↦
      continuous_const.smul ((M k).continuous.comp (continuous_apply k)))
    exact hF.measurable.comp (measurable_pi_lambda _ (fun k ↦ hApply (torusOperatorMode 1 k)))
  apply measurable_of_tendsto_metrizable hCut
  rw [tendsto_pi_nhds]
  intro ω
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hLimit : Tendsto (fun n : ℕ ↦ B * (n : ℝ)⁻¹) atTop (𝓝 0) := by
    have hc : Tendsto (fun _ : ℕ ↦ B) atTop (𝓝 B) := tendsto_const_nhds
    simpa only [mul_zero] using hc.mul
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  refine squeeze_zero' (Eventually.of_forall (fun n ↦ norm_nonneg _)) ?_ hLimit
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  rw [← mul_sub]
  exact (norm_mul_le _ _).trans (mul_le_mul (hU ω) (bareGreenCutoff_error hm hn)
    (norm_nonneg _) hB)

theorem measurable_mul_cutoffGreen_of_apply {Ω : Type*} [MeasurableSpace Ω]
    (U : Ω → UnitTorusOperator) {B : ℝ} (hB : 0 ≤ B) (hU : ∀ ω, ‖U ω‖ ≤ B)
    (hApply : ∀ u, Measurable (fun ω ↦ U ω u))
    (m τ : ℝ) (hm : 0 < m) (hτ : 0 < τ) :
    Measurable (fun ω ↦ U ω * cutoffGreen m τ hm hτ) := by
  simp only [cutoffGreen_eq_bareGreen_comp, ← ContinuousLinearMap.mul_def, ← mul_assoc]
  exact (continuous_mul_right _).measurable.comp
    (measurable_mul_bareGreen_of_apply U hB hU hApply m hm)

theorem measurable_screenedInverse_of_apply {Ω : Type*} [MeasurableSpace Ω]
    (U : Ω → UnitTorusOperator) {B : ℝ} (hB : 0 ≤ B) (hU : ∀ ω, ‖U ω‖ ≤ B)
    (hApply : ∀ u, Measurable (fun ω ↦ U ω u))
    (m τ : ℝ) (hm : 0 < m) (hτ : 0 < τ) :
    Measurable (fun ω ↦ screenedInverse m τ hm hτ (U ω)) :=
  (continuous_const.mul continuous_id).measurable.comp
    (measurable_unitTorusOperator_inverse.comp
      ((continuous_const.sub continuous_id).measurable.comp
        (measurable_mul_cutoffGreen_of_apply U hB hU hApply m τ hm hτ)))

theorem measurable_operator_apply_random {Ω : Type*} [MeasurableSpace Ω]
    (U : Ω → UnitTorusOperator) (hU : ∀ f, Measurable (fun ω ↦ U ω f))
    {v : Ω → UnitTorusL2} (hv : Measurable v) : Measurable (fun ω ↦ U ω (v ω)) := by
  have h : Measurable (fun p : UnitTorusL2 × Ω ↦ U p.2 p.1) :=
    measurable_uncurry_of_continuous_of_measurable (fun ω ↦ (U ω).continuous) hU
  exact h.comp (hv.prodMk measurable_id)

theorem measurable_effectivePotential_apply {Ω : Type*} [MeasurableSpace Ω]
    (U : Ω → UnitTorusOperator) {M : ℝ} (hM : 0 ≤ M) (hU : ∀ ω, ‖U ω‖ ≤ M)
    (hApply : ∀ u, Measurable (fun ω ↦ U ω u))
    {m τ : ℝ} (hm : 0 < m) (hτ : 0 < τ)
    (hUnit : ∀ ω, IsUnit (1 - U ω * cutoffGreen m τ hm hτ)) (u : UnitTorusL2) :
    Measurable (fun ω ↦ effectivePotential (cutoffGreen m τ hm hτ) (U ω) u) := by
  let R (ω : Ω) := screenedInverse m τ hm hτ (U ω)
  have hR : Measurable R := measurable_screenedInverse_of_apply U hM hU hApply m τ hm hτ
  have hRapply (f : UnitTorusL2) : Measurable (fun ω ↦ R ω f) := hR.apply_continuousLinearMap f
  have hURu := measurable_operator_apply_random U hApply
    (measurable_operator_apply_random R hRapply (hApply u))
  have hEq : (fun ω ↦ effectivePotential (cutoffGreen m τ hm hτ) (U ω) u) =
      fun ω ↦ U ω u + U ω (R ω (U ω u)) := by
    funext ω
    rw [(effective_fields_eq_of_screenedInverse hm hτ (hUnit ω)).1]
    rfl
  rw [hEq]
  exact (hApply u).add hURu

theorem measurable_effectiveMarked_apply {Ω : Type*} [MeasurableSpace Ω]
    (U : Ω → UnitTorusOperator) {M : ℝ} (hM : 0 ≤ M) (hU : ∀ ω, ‖U ω‖ ≤ M)
    (hApply : ∀ u, Measurable (fun ω ↦ U ω u))
    {m τ : ℝ} (hm : 0 < m) (hτ : 0 < τ)
    (hUnit : ∀ ω, IsUnit (1 - U ω * cutoffGreen m τ hm hτ)) (u : UnitTorusL2) :
    Measurable (fun ω ↦ effectiveMarked (cutoffGreen m τ hm hτ) (U ω) u) := by
  let R (ω : Ω) := screenedInverse m τ hm hτ (U ω)
  have hR : Measurable R := measurable_screenedInverse_of_apply U hM hU hApply m τ hm hτ
  have hRapply (f : UnitTorusL2) : Measurable (fun ω ↦ R ω f) := hR.apply_continuousLinearMap f
  let v (ω : Ω) := u + R ω (U ω u)
  have hv : Measurable v := measurable_const.add (measurable_operator_apply_random R hRapply (hApply u))
  have hEq : (fun ω ↦ effectiveMarked (cutoffGreen m τ hm hτ) (U ω) u) =
      fun ω ↦ v ω + U ω (R ω (v ω)) := by
    funext ω
    rw [(effective_fields_eq_of_screenedInverse hm hτ (hUnit ω)).2]
    rfl
  rw [hEq]
  exact hv.add (measurable_operator_apply_random U hApply (measurable_operator_apply_random R hRapply hv))

end FixedMass
