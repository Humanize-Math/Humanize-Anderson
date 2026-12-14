import FixedMass.PhysicalHeatCumulantSymmetry
import FixedMass.PhysicalCumulantDuhamel
import FixedMass.PhysicalScreeningEmptySchedule

/-! Invariance of frozen ordinary generator slots on the same physical
law as the original cumulant. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass InnerProductSpace Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 850000 in
theorem physicalHeatCumulant_comp_measurePreserving {Ω Ω' I : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [Fintype I] {μ : Measure Ω} {ν : Measure Ω'}
    {f : Ω → Ω'} (hf : MeasurePreserving f μ ν) {t : ℝ} (ht : 0 < t)
    (V : I → Ω' → UnitTorusOperator) (hV : ∀ i g, Measurable (fun ω ↦ V i ω g))
    (x : I × Bool → UnitTorus) :
    physicalHeatCumulant μ ht (fun i ↦ V i ∘ f) x = physicalHeatCumulant ν ht V x := by
  let X (i : I) (ω : Ω') := physicalHeatSmoothedKernel ht (V i ω) (x (i,false),x (i,true))
  have hX (i : I) : Measurable (X i) :=
    measurable_kernelPair (hV i) (physicalHeatVector ht (x (i,false))) (physicalHeatVector ht (x (i,true)))
  change uvOrderedCumulant μ (fun i ↦ X i ∘ f) = uvOrderedCumulant ν X
  exact uvOrderedCumulant_comp_measurePreserving hf X hX

theorem physicalHeatCumulant_eq_of_conjugate_sample {Ω I : Type*}
    [MeasurableSpace Ω] [Fintype I] {P : Measure Ω}
    {f : Ω → Ω} (hf : MeasurePreserving f P P) {t : ℝ} (ht : 0 < t)
    (V : I → Ω → UnitTorusOperator) (hV : ∀ i g, Measurable (fun ω ↦ V i ω g))
    (T : UnitTorusL2 ≃ₗᵢ[ℂ] UnitTorusL2) (σ : UnitTorus → UnitTorus)
    (hT : ∀ x, T (physicalHeatVector ht x) = physicalHeatVector ht (σ x))
    (hCov : ∀ i ω, V i (f ω) = unitTorusOperatorConjugation T (V i ω))
    (x : I × Bool → UnitTorus) :
    physicalHeatCumulant P ht V (σ ∘ x) = physicalHeatCumulant P ht V x := by
  rw [← physicalHeatCumulant_comp_measurePreserving hf ht V hV (σ ∘ x)]
  unfold physicalHeatCumulant
  congr 1
  funext i ω
  change ⟪physicalHeatVector ht (σ (x (i,false))),
      V i (f ω) (physicalHeatVector ht (σ (x (i,true))))⟫_ℂ = _
  rw [hCov,← hT (x (i,false)),← hT (x (i,true)),unitTorusOperatorConjugation_apply,
    LinearIsometryEquiv.symm_apply_apply,T.inner_map_map] <;> rfl

/-- The derivative inserts this operator in exactly one slot. -/
def ordinaryGeneratorSlots {Ω I : Type*} [Fintype I] (V : Ω → UnitTorusOperator)
    (H : UnitTorusOperator) (i : I) : I → Ω → UnitTorusOperator :=
  Function.update (fun _ ↦ V) i (fun ω ↦ V ω*H*V ω)

theorem measurable_ordinaryGeneratorSlots_apply {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (V : Ω → UnitTorusOperator) (hV : ∀ f, Measurable (fun ω ↦ V ω f))
    (H : UnitTorusOperator) (i j : I) (f : UnitTorusL2) :
    Measurable (fun ω ↦ ordinaryGeneratorSlots V H i j ω f) := by
  by_cases hj : j = i
  · subst j
    change Measurable (fun ω ↦ Function.update (fun _ ↦ V) i (fun ω ↦ V ω*H*V ω) i ω f)
    simp only [Function.update_self, ContinuousLinearMap.mul_apply]
    exact measurable_operator_apply_random V hV (H.measurable.comp (hV f))
  · simpa only [ordinaryGeneratorSlots, Function.update_of_ne hj] using hV f

theorem physicalFrozenCumulantGenerator_eq_sum_generatorSlots {Ω I : Type*} [MeasurableSpace Ω]
    [Fintype I] (P : Measure Ω) {m r₀ t : ℝ} (hm : 0 < m) (hr : 0 < r₀) (ht : 0 < t)
    (U : Ω → UnitTorusOperator) (x : I × Bool → UnitTorus) (s : ℝ) :
    physicalFrozenCumulantGenerator P hm hr ht U x s =
      ∑ i, physicalHeatCumulant P ht
        (ordinaryGeneratorSlots (ordinaryEffectivePath hm r₀ U s) (cutoffHeatLog m hr s) i) x := by
  unfold physicalFrozenCumulantGenerator
  apply Finset.sum_congr rfl
  intro i _
  unfold physicalHeatCumulant
  congr 1
  funext j ω
  by_cases hj : j = i
  · subst j
    simp only [ordinaryGeneratorSlots,Function.update_self]
  · simp only [ordinaryGeneratorSlots,Function.update_of_ne hj]

theorem torusTranslateOperator_cutoffHeatLog (a : UnitTorus) {m r₀ : ℝ} (hr : 0 < r₀) (s : ℝ) :
    torusTranslateOperator a (cutoffHeatLog m hr s) = cutoffHeatLog m hr s := by
  unfold cutoffHeatLog
  rw [torusTranslateOperator_real_smul]
  unfold massiveHeat
  rw [torusTranslateOperator_fourierMultiplier]

set_option maxHeartbeats 1300000 in
theorem physicalOrdinaryGeneratorSlots_translate {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    {P : Measure Ω} [IsProbabilityMeasure P] {m τ t ε B : ℝ} (hm : 0 < m) (hτ : 0 < τ)
    (ht : 0 < t) (hε : 0 < ε) (hB : 0 ≤ B)
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (strength C L : ℝ) {n : ℕ} (q : Fin n → ScreeningRadius)
    (a : UnitTorus) (H : UnitTorusOperator) (hH : torusTranslateOperator a H = H)
    (i : I) (x : I × Bool → UnitTorus) :
    let μ := physicalScreeningProductLaw P L q
    let U := physicalScreeningOnProduct m hm
      (clampedScreeningInitial hB strength ε C (φ.sample W ε) (φ.measurable_sample W ε)) q
    let V (ω : _) := effectivePotential (cutoffGreen m τ hm hτ) (U.operator ω)
    physicalHeatCumulant μ ht (ordinaryGeneratorSlots V H i) ((a + ·) ∘ x) =
      physicalHeatCumulant μ ht (ordinaryGeneratorSlots V H i) x := by
  intro μ U V
  let ξ := φ.sample W ε
  have hξ : Measurable ξ := φ.measurable_sample W ε
  let A₀ (p : Ω × (Fin n → UnitTorusCandidate)) := (ξ p.1,p.2)
  have hA₀ : Measurable A₀ := hξ.prodMap measurable_id
  let P' := P.map ξ
  letI : IsProbabilityMeasure P' := isProbabilityMeasure_map hξ.aemeasurable
  let μ' := physicalScreeningProductLaw P' L q
  have hA₀p : MeasurePreserving A₀ μ μ' := ⟨hA₀,by
    change (physicalScreeningProductLaw P L q).map (Prod.map ξ id) = _
    rw [physicalScreeningProductLaw,← Measure.map_prod_map _ _ hξ measurable_id,Measure.map_id]
    rfl⟩
  let U₀ := canonicalClampedScreeningInitial hB strength ε C
  let U' := physicalScreeningOnProduct m hm U₀ q
  let K := cutoffGreen m τ hm hτ
  let V' (ω : _) := effectivePotential K (U'.operator ω)
  have hU₀ : U₀.reindex ξ hξ = clampedScreeningInitial hB strength ε C ξ hξ :=
    ScreeningPotentialSection.ext_value_bound rfl rfl
  have hU' : U'.reindex A₀ hA₀ = U := by
    change U'.reindex (Prod.map ξ id) _ = _
    rw [physicalScreeningOnProduct_reindex,hU₀]
  have hVEq (ω : Ω × (Fin n → UnitTorusCandidate)) : V' (A₀ ω) = V ω := by
    have h := congrArg (fun A : ScreeningPotentialSection (Ω × (Fin n → UnitTorusCandidate)) ↦ A.operator ω) hU'
    change (U'.reindex A₀ hA₀).operator ω = U.operator ω at h
    rw [U'.operator_reindex] at h
    exact congrArg (effectivePotential K) h
  let B (q : C(UnitTorus, ℂ)) := q.comp ⟨(·-a),continuous_id.sub continuous_const⟩
  have hB' : MeasurePreserving B P' P' := φ.measurePreserving_sample_translate W hε a
  let A := mapScreeningSamples (n := n) B (a + ·)
  have hA : MeasurePreserving A μ' μ' :=
    measurePreserving_mapScreeningSamples L q hB' (measurePreserving_add_left volume a)
  have hUB : U₀.reindex B hB'.measurable = U₀.translate a :=
    ScreeningPotentialSection.ext_value_bound rfl rfl
  have hUA : U'.reindex A hA.measurable = U'.translate a :=
    physicalScreeningOnProduct_translate m hm U₀ q a B hB'.measurable hUB
  let T := torusTranslationIsometry a
  let R := unitTorusOperatorConjugation T
  have hRH : R H = H := hH
  have hVCov (ω : C(UnitTorus, ℂ) × (Fin n → UnitTorusCandidate)) : V' (A ω) = R (V' ω) := by
    have h := congrArg (fun S : ScreeningPotentialSection (C(UnitTorus, ℂ) × (Fin n → UnitTorusCandidate)) ↦
      S.operator ω) hUA
    change (U'.reindex A hA.measurable).operator ω = (U'.translate a).operator ω at h
    rw [U'.operator_reindex,U'.operator_translate] at h
    change effectivePotential K (U'.operator (A ω)) = _
    rw [h,effectivePotential_translate a m τ hm hτ]
    rfl
  have hV' (f : UnitTorusL2) : Measurable (fun ω ↦ V' ω f) :=
    measurable_effectivePotential_total_apply U'.operator U'.bound_nonneg U'.operator_norm_le U'.operator_measurable
      m τ hm hτ f
  let G := ordinaryGeneratorSlots V H i
  let G' := ordinaryGeneratorSlots V' H i
  have hG' (j : I) (f : UnitTorusL2) : Measurable (fun ω ↦ G' j ω f) :=
    measurable_ordinaryGeneratorSlots_apply V' hV' H i j f
  have hGV : (fun j ↦ G' j ∘ A₀) = G := by
    funext j ω
    by_cases hj : j = i
    · subst j
      simp only [G,G',ordinaryGeneratorSlots,Function.comp_apply,Function.update_self,hVEq]
    · simp only [G,G',ordinaryGeneratorSlots,Function.comp_apply,Function.update_of_ne hj,hVEq]
  have hGCov (j : I) (ω : C(UnitTorus, ℂ) × (Fin n → UnitTorusCandidate)) :
      G' j (A ω) = R (G' j ω) := by
    by_cases hj : j = i
    · subst j
      simp only [G',ordinaryGeneratorSlots,Function.update_self,hVCov,map_mul,hRH]
    · simp only [G',ordinaryGeneratorSlots,Function.update_of_ne hj,hVCov]
  change physicalHeatCumulant μ ht G ((a+·) ∘ x) = physicalHeatCumulant μ ht G x
  rw [← hGV,physicalHeatCumulant_comp_measurePreserving hA₀p ht G' hG',
    physicalHeatCumulant_comp_measurePreserving hA₀p ht G' hG']
  exact physicalHeatCumulant_eq_of_conjugate_sample hA ht G' hG' T (a+·)
    (physicalHeatVector_translate ht a) hGCov x

set_option maxHeartbeats 850000 in
theorem physicalFrozenCumulantGenerator_reflect {Ω I : Type*}
    [MeasurableSpace Ω] [Fintype I] {P : Measure Ω} [IsProbabilityMeasure P]
    {m r₀ t s d D ε B : ℝ} (hm : 0 < m) (hr : 0 < r₀) (ht : 0 < t)
    (hd : 0 < d) (hD : 0 ≤ D) (hε : 0 < ε) (hB : 0 ≤ B)
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (strength C L : ℝ) {n : ℕ} (q : Fin n → ScreeningRadius) (x : I × Bool → UnitTorus) :
    let μ := physicalScreeningProductLaw P L q
    let U := physicalScreeningOnProduct m hm
      (clampedScreeningInitial hB strength ε C (φ.sample W ε) (φ.measurable_sample W ε)) q
    (∀ u ∈ Metric.ball s d, ∀ ω, IsUnit (1 - U.operator ω * cutoffGreenLog m hm r₀ u)) →
    (∀ u ∈ Metric.ball s d, ∀ ω, ‖ordinaryEffectivePath hm r₀ U.operator u ω‖ ≤ D) →
    (∀ u ∈ Metric.ball s d, ‖cutoffHeatLog m hr u‖ ≤ D) →
    physicalFrozenCumulantGenerator μ hm hr ht U.operator (Neg.neg ∘ x) s =
      physicalFrozenCumulantGenerator μ hm hr ht U.operator x s := by
  intro μ U hUnit hBound hHeat
  let F (u : ℝ) (z : I × Bool → UnitTorus) :=
    physicalHeatCumulant μ ht (fun _ : I ↦ ordinaryEffectivePath hm r₀ U.operator u) z
  have hDeriv (z : I × Bool → UnitTorus) :
      HasDerivAt (fun u ↦ F u z) (physicalFrozenCumulantGenerator μ hm hr ht U.operator z s) s :=
    physicalHeatCumulant_hasDerivAt_frozenGenerator μ hm hr ht hd U.bound_nonneg hD U.operator
      U.operator_norm_le U.operator_measurable hUnit hBound hHeat z
  have hEq (u : ℝ) : F u (Neg.neg ∘ x) = F u x := by
    have hτ := cutoffTime_pos hr u
    have hK : cutoffGreenLog m hm r₀ u = cutoffGreen m (cutoffTime r₀ u) hm hτ :=
      cutoffGreenPath_of_pos hm hτ
    have h := physicalEffectiveCumulant_reflect ht φ W m (cutoffTime r₀ u) hm hτ hB hε strength C L q
      (fun _ : I ↦ false) x
    change physicalHeatCumulant μ ht (fun _ : I ↦ ordinaryEffectivePath hm r₀ U.operator u) (Neg.neg ∘ x) =
      physicalHeatCumulant μ ht (fun _ : I ↦ ordinaryEffectivePath hm r₀ U.operator u) x
    unfold ordinaryEffectivePath
    rw [hK]
    simpa only [μ,U,physicalEffectiveCumulant,Bool.false_eq_true,if_false] using h
  have h' := (hDeriv (Neg.neg ∘ x)).congr_of_eventuallyEq (.of_forall fun u ↦ (hEq u).symm)
  exact h'.unique (hDeriv x)

end FixedMass
