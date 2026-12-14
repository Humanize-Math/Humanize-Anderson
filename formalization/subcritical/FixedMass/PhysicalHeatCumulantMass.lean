import FixedMass.PhysicalHeatCumulantSymmetry
import FixedMass.QuadraticTightnessNoiseHeat
import FixedMass.CumulantIndependentSplit
import PAM4D.TaggedProjectedArray
import PAM4D.TorusWardFirstMode

/-! The spatial mass of a heat-smoothed kernel and its constant mode. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory
open scoped BigOperators ENNReal InnerProductSpace

namespace FixedMass
noncomputable section

local instance physicalHeatCumulantMass_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem unitTorusMode_zero_coe_one :
    ⇑(torusOperatorMode 1 (0 : Grid 4)) =ᵐ[(volume : Measure UnitTorus)] fun _ ↦ (1 : ℂ) := by
  simpa only [inv_one, one_pow, Complex.ofReal_one] using (torusOperatorMode_zero_coe (L := 1))

theorem torusFourierHeat_apply_unit_zeroMode {t : ℝ} (ht : 0 < t) :
    torusFourierHeat t ht.le (torusOperatorMode 1 (0 : Grid 4)) = torusOperatorMode 1 (0 : Grid 4) := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext j
  rw [torusFourierHeat_repr]
  simp only [← torusOperatorFourierBasis_apply, HilbertBasis.repr_self, lp.coeFn_single, Pi.single_apply]
  split_ifs with hj
  · subst j
    simp [torusHeatSymbol, squareSum, periodicFrequency, gridPoint]
  · simp

theorem unitTorus_integral_eq_inner_zeroMode (f : UnitTorusL2) :
    (∫ x, f x) = ⟪torusOperatorMode 1 (0 : Grid 4), f⟫_ℂ := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [unitTorusMode_zero_coe_one] with x hx
  simp only [hx, RCLike.inner_apply, map_one, mul_one]

/-- Heat smoothing preserves the entire mass of a bounded kernel on the
unit torus, even when the unsmoothed kernel is a distribution. -/
theorem integral_physicalHeatSmoothedKernel_eq_constant {t : ℝ} (ht : 0 < t) (V : UnitTorusOperator) :
    (∫ z, physicalHeatSmoothedKernel ht V z ∂(volume : Measure UnitTorus).prod volume) =
      ⟪torusOperatorMode 1 (0 : Grid 4), V (torusOperatorMode 1 (0 : Grid 4))⟫_ℂ := by
  let e := torusOperatorMode 1 (0 : Grid 4)
  let ν : Measure UnitTorus := volume
  let S := torusFourierHeat (L := 1) t ht.le
  let K := physicalHeatSmoothedKernel ht V
  have hK : Integrable K (ν.prod ν) := (continuous_physicalHeatSmoothedKernel ht V).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hApply := physicalHeatSmoothedKernel_is_integral_kernel ht V e
  have hConst : (fun x ↦ ∫ y, K (x, y) ∂ν) =ᵐ[ν] ⇑(S (V (S e))) := by
    have hPoint (x : UnitTorus) : (∫ y, K (x, y) ∂ν) = ∫ y, K (x, y) * e y ∂ν :=
      integral_congr_ae (unitTorusMode_zero_coe_one.mono fun y hy ↦ by
        change e y = 1 at hy
        change K (x, y) = K (x, y) * e y
        rw [hy, mul_one])
    exact Filter.EventuallyEq.trans (ae_of_all _ hPoint) hApply
  have hS : S e = e := torusFourierHeat_apply_unit_zeroMode ht
  calc
    _ = ∫ x, ∫ y, K (x, y) ∂ν ∂ν := integral_prod K hK
    _ = ∫ x, S (V (S e)) x ∂ν := integral_congr_ae hConst
    _ = ⟪e, S (V e)⟫_ℂ := by rw [hS, unitTorus_integral_eq_inner_zeroMode]
    _ = _ := by rw [← torusFourierHeat_inner_symmetric ht.le, hS]

/-- The spatial mass of the literal microscopic multiplication kernel
is the same constant Gaussian coordinate used in §11.1. -/
theorem ae_integral_physicalHeatSmoothed_microscopicNoise_eq_constant
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) (φ : UnitTorusMollifier)
    {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t) (g : ℝ) :
    (fun ω ↦ (∫ z, physicalHeatSmoothedKernel ht (torusMultiplication ((g : ℂ) • φ.sample W ε ω)) z
      ∂(volume : Measure UnitTorus).prod volume).re) =ᵐ[P]
      fun ω ↦ g * W.evaluate (torusConstantNoiseTest 1) ω := by
  filter_upwards [ae_integral_mollified_actual_noise_eq_constant W φ hε] with ω hω
  rw [integral_physicalHeatSmoothedKernel_eq_constant]
  change (torusOperatorKernelCoeff (torusMultiplication ((g : ℂ) • φ.sample W ε ω)) 0 0).re = _
  rw [torusOperatorKernelCoeff_zero_multiplication]
  simp only [inv_one, one_pow, Complex.ofReal_one, one_mul, ContinuousMap.smul_apply, smul_eq_mul, integral_const_mul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hI : Integrable ((φ.sample W ε ω) : UnitTorus → ℂ) volume :=
    (φ.sample W ε ω).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [show (∫ z, (φ.sample W ε ω) z).re = ∫ z, ((φ.sample W ε ω) z).re from (integral_re hI).symm, hω]

theorem physicalHeatSmoothedKernel_mul_eq_integral {t : ℝ} (ht : 0 < t)
    (v : C(UnitTorus, ℂ)) (x y : UnitTorus) :
    physicalHeatSmoothedKernel ht (torusMultiplication v) (x, y) =
      ∫ z, (unitHeatNoiseTest ht x y z : ℂ) * v z := by
  let a := physicalHeatVector ht x
  let b := physicalHeatVector ht y
  let c := torusMultiplication v b
  change ⟪a, c⟫_ℂ = _
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [eventuallyEq_physicalHeatVector ht x, eventuallyEq_physicalHeatVector ht y,
    torusMultiplication_coe v b] with z hA hB hC
  change a z = torusHeatKernel 1 t (x, z) at hA
  change b z = torusHeatKernel 1 t (y, z) at hB
  change c z = v z * b z at hC
  rw [hC, hA, hB, RCLike.inner_apply]
  change v z * torusHeatKernel 1 t (y, z) * star (torusHeatKernel 1 t (x, z)) = _
  simp only [torusHeatKernel, Complex.star_def, Complex.conj_ofReal, unitHeatNoiseTest, ContinuousMap.coe_mk,
    Complex.ofReal_mul]
  ring

theorem physicalHeatSmoothedKernel_microscopicNoise_real
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) (φ : UnitTorusMollifier)
    (ε : ℝ) {t : ℝ} (ht : 0 < t) (g : ℝ) (x y : UnitTorus) (ω : Ω) :
    physicalHeatSmoothedKernel ht (torusMultiplication ((g : ℂ) • φ.sample W ε ω)) (x, y) =
      ((g * ∫ z, unitHeatNoiseTest ht x y z * (φ.sample W ε ω z).re : ℝ) : ℂ) := by
  rw [physicalHeatSmoothedKernel_mul_eq_integral, ← integral_const_mul, ← integral_complex_ofReal]
  apply integral_congr_ae
  exact ae_of_all _ fun z ↦ by
    have hReal : (φ.sample W ε ω z : ℂ) = (((φ.sample W ε ω z).re : ℝ) : ℂ) := by
      apply Complex.ext
      · simp
      · simp [φ.sample_real]
    simp only [ContinuousMap.smul_apply, smul_eq_mul, Complex.ofReal_mul]
    rw [hReal]
    simp only [Complex.ofReal_re]
    ring

/-- Anchor any stationary physical two-slot cumulant at one of its
four endpoints. The unit torus contributes a Haar mass factor of one. -/
theorem physicalRelativeCumulant_two_integral_eq_full
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {t : ℝ} (ht : 0 < t)
    (V : Fin 2 → Ω → UnitTorusOperator) (e : Fin 2 × Bool ≃ Fin 4)
    (hI : Integrable (physicalHeatCumulant P ht V))
    (hSta : ∀ a z, physicalHeatCumulant P ht V ((a + ·) ∘ z) = physicalHeatCumulant P ht V z) :
    (∫ z, physicalRelativeCumulant P ht V e z) = ∫ z, physicalHeatCumulant P ht V z := by
  let F (z : Fin 4 → UnitTorus) := physicalHeatCumulant P ht V (z ∘ e)
  let E := MeasurableEquiv.piCongrLeft (fun _ : Fin 2 × Bool ↦ UnitTorus) e.symm
  have hE := volume_measurePreserving_piCongrLeft (fun _ : Fin 2 × Bool ↦ UnitTorus) e.symm
  have hEq (z : Fin 4 → UnitTorus) : E z = z ∘ e := by
    funext j
    have h := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin 2 × Bool ↦ UnitTorus) e.symm z (e j)
    simpa only [e.symm_apply_apply, Function.comp_apply] using h
  have hFI : Integrable F := by
    have h := (hE.integrable_comp_emb E.measurableEmbedding).mpr hI
    change Integrable (fun z ↦ physicalHeatCumulant P ht V (E z)) at h
    simpa only [hEq] using h
  have hFSta (a : UnitTorus) (z : Fin 4 → UnitTorus) : F (fun j ↦ a + z j) = F z :=
    hSta a (z ∘ e)
  have h := stationaryKernel_anchored_mass (n := 3) 1 F hFI hFSta
  rw [one_pow, one_smul] at h
  have hFull := hE.integral_comp' (physicalHeatCumulant P ht V)
  change (∫ z : Fin 4 → UnitTorus, physicalHeatCumulant P ht V (E z)) = _ at hFull
  rw [show (fun z : Fin 4 → UnitTorus ↦ physicalHeatCumulant P ht V (E z)) = F from
    funext fun z ↦ congrArg _ (hEq z)] at hFull
  exact h.symm.trans hFull

open scoped Classical

set_option maxHeartbeats 900000 in
/-- The full-spatial mass of the stochastic two-slot cumulant is the
cumulant of the actual constant Fourier observations. The integrability
conditions are the block moments used by the stochastic cumulant. -/
theorem integral_physicalHeatCumulant_two_eq_constant
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {t : ℝ} (ht : 0 < t)
    (V : Fin 2 → Ω → UnitTorusOperator)
    (hI : ∀ (p : Setoid (Fin 2)) (b : Quotient p), Integrable
      (fun z : (UVDependentBlock p b → UnitTorus × UnitTorus) × Ω ↦
        ∏ i : UVDependentBlock p b, physicalHeatSmoothedKernel ht (V i.1 z.2) (z.1 i))
      ((Measure.pi (fun _ : UVDependentBlock p b ↦ (volume : Measure UnitTorus).prod volume)).prod P)) :
    (∫ z, physicalHeatCumulant P ht V z) = uvOrderedCumulant P (fun i ω ↦
      ⟪torusOperatorMode 1 (0 : Grid 4), V i ω (torusOperatorMode 1 (0 : Grid 4))⟫_ℂ) := by
  let ν : Measure (UnitTorus × UnitTorus) := (volume : Measure UnitTorus).prod volume
  let Y (i : Fin 2) (z : UnitTorus × UnitTorus) (ω : Ω) := physicalHeatSmoothedKernel ht (V i ω) z
  let F (z : Fin 2 → UnitTorus × UnitTorus) := uvOrderedCumulant P (fun i ↦ Y i (z i))
  let E := taggedCovarianceEndpointArrayEquiv4 (L := 1)
  let D := MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ UnitTorus × UnitTorus)
  have hD : MeasurePreserving D (Measure.pi (fun _ : Fin 2 ↦ ν)) (ν.prod ν) :=
    measurePreserving_piFinTwo (fun _ : Fin 2 ↦ ν)
  have hE : MeasurePreserving E (ν.prod ν) volume := taggedCovarianceEndpointArrayEquiv4_measurePreserving
  have hED : MeasurePreserving (D.trans E) (Measure.pi (fun _ : Fin 2 ↦ ν)) volume := hE.comp hD
  have hF (z : Fin 2 → UnitTorus × UnitTorus) : physicalHeatCumulant P ht V (E (D z)) = F z := by
    unfold physicalHeatCumulant F Y
    apply congrArg (uvOrderedCumulant P)
    funext i ω
    rw [show E (D z) (i, false) = (z i).1 from by fin_cases i <;> rfl,
      show E (D z) (i, true) = (z i).2 from by fin_cases i <;> rfl]
  calc
    _ = ∫ z, physicalHeatCumulant P ht V (E (D z)) ∂Measure.pi (fun _ : Fin 2 ↦ ν) :=
      (hED.integral_comp' (physicalHeatCumulant P ht V)).symm
    _ = ∫ z, F z ∂Measure.pi (fun _ : Fin 2 ↦ ν) := integral_congr_ae (ae_of_all _ hF)
    _ = uvOrderedCumulant P (fun i ω ↦ ∫ z, Y i z ω ∂ν) :=
      uvOrderedCumulant_integral_product (P := P) (fun _ : Fin 2 ↦ ν) Y hI
    _ = _ := congrArg (uvOrderedCumulant P) (funext fun i ↦ funext fun ω ↦
      integral_physicalHeatSmoothedKernel_eq_constant ht (V i ω))

/-- The two physical operators entering the mixed V–Z covariance. -/
def physicalMixedVZOperators {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (m τ : ℝ) (hm : 0 < m) (hτ : 0 < τ) {B : ℝ} (hB : 0 ≤ B)
    (strength ε counterterm : ℝ) {n : ℕ} (q : Fin n → ScreeningRadius) :
    Fin 2 → (Ω × (Fin n → UnitTorusCandidate)) → UnitTorusOperator :=
  let ξ := φ.sample W ε
  let U := physicalScreeningOnProduct m hm
    (clampedScreeningInitial hB strength ε counterterm ξ (φ.measurable_sample W ε)) q
  ![fun p ↦ effectivePotential (cutoffGreen m τ hm hτ) (U.operator p),
    fun p ↦ torusMultiplication ((coupling strength ε : ℂ) • ξ p.1)]

set_option maxHeartbeats 1100000 in
/-- Joint stationarity of the actual effective kernel and its microscopic
white-noise insertion under the same translation and same randomness. -/
theorem physicalMixedVZCumulant_translate_slots
    {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] {P : Measure Ω} [IsProbabilityMeasure P]
    {t B ε : ℝ} (ht : 0 < t) (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (m τ : ℝ) (hm : 0 < m) (hτ : 0 < τ) (hB : 0 ≤ B) (hε : 0 < ε)
    (strength counterterm L : ℝ) {n : ℕ} (q : Fin n → ScreeningRadius)
    (choice : I → Fin 2) (z : I × Bool → UnitTorus) (a : UnitTorus) :
    let μ := physicalScreeningProductLaw P L q
    let V := physicalMixedVZOperators φ W m τ hm hτ hB strength ε counterterm q
    physicalHeatCumulant μ ht (V ∘ choice) ((a + ·) ∘ z) = physicalHeatCumulant μ ht (V ∘ choice) z := by
  intro μ V
  let ξ := φ.sample W ε
  have hξ : Measurable ξ := φ.measurable_sample W ε
  let T (p : Ω × (Fin n → UnitTorusCandidate)) := (ξ p.1, p.2)
  have hT : Measurable T := hξ.prodMap measurable_id
  let μ₀ := P.map ξ
  letI : IsProbabilityMeasure μ₀ := isProbabilityMeasure_map hξ.aemeasurable
  let μ' := physicalScreeningProductLaw μ₀ L q
  have hMap : μ.map T = μ' := by
    change (physicalScreeningProductLaw P L q).map (Prod.map ξ id) = _
    rw [physicalScreeningProductLaw, ← Measure.map_prod_map _ _ hξ measurable_id, Measure.map_id]
    rfl
  let U₀ := canonicalClampedScreeningInitial hB strength ε counterterm
  let U := physicalScreeningOnProduct m hm U₀ q
  let U' := physicalScreeningOnProduct m hm (clampedScreeningInitial hB strength ε counterterm ξ hξ) q
  have hU₀ : U₀.reindex ξ hξ = clampedScreeningInitial hB strength ε counterterm ξ hξ :=
    ScreeningPotentialSection.ext_value_bound rfl rfl
  have hU : U.reindex T hT = U' := by
    change U.reindex (Prod.map ξ id) _ = U'
    rw [physicalScreeningOnProduct_reindex, hU₀]
  let b (u : C(UnitTorus, ℂ)) := u.comp ⟨(· - a), continuous_id.sub continuous_const⟩
  have hb : MeasurePreserving b μ₀ μ₀ := φ.measurePreserving_sample_translate W hε a
  let A := mapScreeningSamples (n := n) b (a + ·)
  have hA : MeasurePreserving A μ' μ' :=
    measurePreserving_mapScreeningSamples L q hb (measurePreserving_add_left volume a)
  have hU₁ : U₀.reindex b hb.measurable = U₀.translate a :=
    ScreeningPotentialSection.ext_value_bound rfl rfl
  have hU₂ : U.reindex A hA.measurable = U.translate a :=
    physicalScreeningOnProduct_translate m hm U₀ q a b hb.measurable hU₁
  let K := cutoffGreen m τ hm hτ
  let c : ℂ := coupling strength ε
  let C : Fin 2 → (C(UnitTorus, ℂ) × (Fin n → UnitTorusCandidate)) → UnitTorusOperator :=
    ![fun p ↦ effectivePotential K (U.operator p), fun p ↦ torusMultiplication (c • p.1)]
  have hC (i : Fin 2) (f : UnitTorusL2) : Measurable (fun p ↦ C i p f) := by
    fin_cases i
    · exact measurable_fst.comp (U.measurable_effectiveAction m τ hm hτ f)
    · exact (ContinuousLinearMap.apply ℂ UnitTorusL2 f).continuous.measurable.comp
        (torusMultiplicationCLM.continuous.measurable.comp (measurable_const.smul measurable_fst))
  have hTrans (p : C(UnitTorus, ℂ) × (Fin n → UnitTorusCandidate)) (i : Fin 2) :
      C i (A p) = torusTranslateOperator a (C i p) := by
    fin_cases i
    · change effectivePotential K (U.operator (A p)) = torusTranslateOperator a (effectivePotential K (U.operator p))
      rw [← U.operator_reindex A hA.measurable, hU₂, U.operator_translate, effectivePotential_translate]
    · change torusMultiplication (c • b p.1) = torusTranslateOperator a (torusMultiplication (c • p.1))
      rw [torusTranslateOperator_multiplication]
      rfl
  have hOrig (p : Ω × (Fin n → UnitTorusCandidate)) (i : Fin 2) : C i (T p) = V i p := by
    fin_cases i
    · change effectivePotential K (U.operator (T p)) = effectivePotential K (U'.operator p)
      rw [← U.operator_reindex T hT, hU]
    · rfl
  let Y (z' : I × Bool → UnitTorus) (p : C(UnitTorus, ℂ) × (Fin n → UnitTorusCandidate)) (i : I) :=
    physicalHeatSmoothedKernel ht (C (choice i) p) (z' (i, false), z' (i, true))
  have hY (z' : I × Bool → UnitTorus) : Measurable (Y z') :=
    measurable_pi_lambda _ fun i ↦ (innerSL ℂ (physicalHeatVector ht (z' (i, false)))).measurable.comp
      (hC (choice i) (physicalHeatVector ht (z' (i, true))))
  let za := (a + ·) ∘ z
  have hYTrans : Y za ∘ A = Y z := by
    funext p i
    dsimp only [Function.comp_apply, Y]
    rw [hTrans p (choice i)]
    change ⟪physicalHeatVector ht (a + z (i, false)),
      (torusTranslateOperator a (C (choice i) p)) (physicalHeatVector ht (a + z (i, true)))⟫_ℂ = _
    rw [← physicalHeatVector_translate ht a, ← physicalHeatVector_translate ht a]
    change ⟪(torusTranslationIsometry a) (physicalHeatVector ht (z (i, false))),
      (torusTranslationIsometry a) (C (choice i) p ((torusTranslationIsometry a).symm
        ((torusTranslationIsometry a) (physicalHeatVector ht (z (i, true))))))⟫_ℂ = _
    rw [LinearIsometryEquiv.symm_apply_apply, (torusTranslationIsometry a).inner_map_map]
    rfl
  have hLaw : μ'.map (Y za) = μ'.map (Y z) := by
    rw [← hYTrans, ← Measure.map_map (hY za) hA.measurable, hA.map_eq]
  let G (z' : I × Bool → UnitTorus) (p : Ω × (Fin n → UnitTorusCandidate)) (i : I) :=
    physicalHeatSmoothedKernel ht (V (choice i) p) (z' (i, false), z' (i, true))
  have hG (z' : I × Bool → UnitTorus) : Y z' ∘ T = G z' := by
    funext p i
    dsimp only [Function.comp_apply, Y, G]
    rw [hOrig]
  have hGMeas (z' : I × Bool → UnitTorus) (i : I) : Measurable (fun p ↦ G z' p i) := by
    exact (measurable_pi_apply i).comp (hG z' ▸ (hY z').comp hT)
  have hGLaw : μ.map (G za) = μ.map (G z) := by
    rw [← hG za, ← hG z, ← Measure.map_map (hY za) hT, ← Measure.map_map (hY z) hT, hMap, hLaw]
  exact uvOrderedCumulant_eq_of_joint_law (fun i p ↦ G za p i) (fun i p ↦ G z p i)
    (hGMeas za) (hGMeas z) hGLaw

theorem physicalMixedVZCumulant_translate
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {t B ε : ℝ} (ht : 0 < t) (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (m τ : ℝ) (hm : 0 < m) (hτ : 0 < τ) (hB : 0 ≤ B) (hε : 0 < ε)
    (strength counterterm L : ℝ) {n : ℕ} (q : Fin n → ScreeningRadius)
    (z : Fin 2 × Bool → UnitTorus) (a : UnitTorus) :
    let μ := physicalScreeningProductLaw P L q
    let V := physicalMixedVZOperators φ W m τ hm hτ hB strength ε counterterm q
    physicalHeatCumulant μ ht V ((a + ·) ∘ z) = physicalHeatCumulant μ ht V z :=
  physicalMixedVZCumulant_translate_slots ht φ W m τ hm hτ hB hε strength counterterm L q id z a

/-- The microscopic operator's constant Fourier entry is the real
constant-mode coordinate of the same original white noise. -/
theorem ae_constantMode_microscopicNoise_eq_whiteNoise
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {ε : ℝ} (hε : 0 < ε) (g : ℝ) :
    (fun ω ↦ ⟪torusOperatorMode 1 (0 : Grid 4),
      torusMultiplication ((g : ℂ) • φ.sample W ε ω) (torusOperatorMode 1 (0 : Grid 4))⟫_ℂ) =ᵐ[P]
      fun ω ↦ ((g * W.evaluate (torusConstantNoiseTest 1) ω : ℝ) : ℂ) := by
  filter_upwards [ae_integral_mollified_actual_noise_eq_constant W φ hε] with ω hω
  change torusOperatorKernelCoeff (torusMultiplication ((g : ℂ) • φ.sample W ε ω)) 0 0 = _
  rw [torusOperatorKernelCoeff_zero_multiplication]
  simp only [inv_one, one_pow, Complex.ofReal_one, one_mul, ContinuousMap.smul_apply, smul_eq_mul, integral_const_mul,
    Complex.ofReal_mul]
  congr 1
  have h : (∫ z, (φ.sample W ε ω) z) = (∫ z, ((φ.sample W ε ω) z).re : ℝ) := by
    rw [← integral_complex_ofReal]
    apply integral_congr_ae
    exact ae_of_all _ fun z ↦ Complex.ext (by simp) (by simp [φ.sample_real])
  exact h.trans (congrArg Complex.ofReal hω)

set_option maxHeartbeats 850000 in
/-- The mixed diagonal mass in §11.1 is `g E[z F]` on the actual product
law, with `z` the original constant Gaussian coordinate. -/
theorem integral_physicalRelativeMixedVZCumulant_eq_g_mul_constantMoment
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {t B ε : ℝ} (ht : 0 < t) (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (m τ : ℝ) (hm : 0 < m) (hτ : 0 < τ) (hB : 0 ≤ B) (hε : 0 < ε)
    (strength counterterm L : ℝ) {n : ℕ} (q : Fin n → ScreeningRadius) (e : Fin 2 × Bool ≃ Fin 4)
    (hMass : Integrable (physicalHeatCumulant (physicalScreeningProductLaw P L q) ht
      (physicalMixedVZOperators φ W m τ hm hτ hB strength ε counterterm q)))
    (hI : let V := physicalMixedVZOperators φ W m τ hm hτ hB strength ε counterterm q
      let μ := physicalScreeningProductLaw P L q
      ∀ (p : Setoid (Fin 2)) (b : Quotient p), Integrable
        (fun z : (UVDependentBlock p b → UnitTorus × UnitTorus) × (Ω × (Fin n → UnitTorusCandidate)) ↦
          ∏ i : UVDependentBlock p b, physicalHeatSmoothedKernel ht (V i.1 z.2) (z.1 i))
        ((Measure.pi (fun _ : UVDependentBlock p b ↦ (volume : Measure UnitTorus).prod volume)).prod μ)) :
    let μ := physicalScreeningProductLaw P L q
    let V := physicalMixedVZOperators φ W m τ hm hτ hB strength ε counterterm q
    let u := torusOperatorMode 1 (0 : Grid 4)
    (∫ z, physicalRelativeCumulant μ ht V e z) =
      (coupling strength ε : ℂ) * ∫ p, ⟪u, V 0 p u⟫_ℂ * (W.evaluate (torusConstantNoiseTest 1) p.1 : ℂ) ∂μ := by
  intro μ V u
  let g := coupling strength ε
  let Y (i : Fin 2) (p : Ω × (Fin n → UnitTorusCandidate)) := ⟪u, V i p u⟫_ℂ
  rw [physicalRelativeCumulant_two_integral_eq_full μ ht V e hMass
      (fun a z ↦ physicalMixedVZCumulant_translate ht φ W m τ hm hτ hB hε strength counterterm L q z a),
    integral_physicalHeatCumulant_two_eq_constant μ ht V hI, uvOrderedCumulant_two]
  let Nz (p : Ω × (Fin n → UnitTorusCandidate)) := (W.evaluate (torusConstantNoiseTest 1) p.1 : ℂ)
  let ν := Measure.pi (fun k ↦ poissonCandidates unitTorusMarkedCentreLaw ((q k).poissonRate L))
  letI : ∀ k : Fin n, IsProbabilityMeasure (poissonCandidates unitTorusMarkedCentreLaw ((q k).poissonRate L)) :=
    fun k ↦ poissonCandidates_isProbabilityMeasure unitTorusMarkedCentreLaw ((q k).poissonRate L)
  letI : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure (Measure.pi
    (fun k ↦ poissonCandidates unitTorusMarkedCentreLaw ((q k).poissonRate L))))
  have hNz : Y 1 =ᵐ[μ] fun p ↦ (g : ℂ) * Nz p := by
    have h := (Measure.quasiMeasurePreserving_fst (μ := P) (ν := ν)).ae
      (ae_constantMode_microscopicNoise_eq_whiteNoise φ W hε g)
    filter_upwards [h] with p hp
    simpa only [Complex.ofReal_mul] using hp
  have hNzMean : (∫ p, Nz p ∂μ) = 0 := by
    have h := integral_prod_mul (μ := P) (ν := ν)
      (fun ω ↦ (W.evaluate (torusConstantNoiseTest 1) ω : ℂ)) (fun _ ↦ (1 : ℂ))
    simpa only [Nz, μ, physicalScreeningProductLaw, ν, mul_one, integral_const, zero_mul,
      integral_complex_ofReal, whiteNoise_terminalMean_eq_zero W, Complex.ofReal_zero] using h
  have hYMean : (∫ p, Y 1 p ∂μ) = 0 := by
    rw [integral_congr_ae hNz, integral_const_mul, hNzMean, mul_zero]
  change (∫ p, Y 0 p * Y 1 p ∂μ) - (∫ p, Y 0 p ∂μ) * (∫ p, Y 1 p ∂μ) =
    (g : ℂ) * ∫ p, Y 0 p * Nz p ∂μ
  rw [hYMean, mul_zero, sub_zero, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hNz] with p hp
  change Y 0 p * Y 1 p = (g : ℂ) * (Y 0 p * Nz p)
  rw [hp]
  ring

end
end FixedMass
