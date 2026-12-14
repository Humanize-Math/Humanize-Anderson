import FixedMass.PhysicalGeneratorSymmetry
import FixedMass.PhysicalCumulantValidMarks

/-! Each separate marked frozen insertion preserves translation
invariance on the true physical Gaussian--Poisson law. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def markedEffectiveChoice (K A : UnitTorusOperator) (mark : Bool) : UnitTorusOperator :=
  if mark then effectiveMarked K A else effectivePotential K A

def physicalMixedMarkedGeneratorSlots {Ω I : Type*} [Fintype I] (K H : UnitTorusOperator)
    (U : Ω → UnitTorusOperator) (mark : I → Bool) (left right : Bool) (i : I) :
    I → Ω → UnitTorusOperator :=
  Function.update (fun j ω => markedEffectiveChoice K (U ω) (mark j)) i
    (fun ω => markedEffectiveChoice K (U ω) left*H*markedEffectiveChoice K (U ω) right)

set_option maxHeartbeats 2400000 in
theorem physicalMixedMarkedGeneratorSlots_translate {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    {P : Measure Ω} [IsProbabilityMeasure P] {m τ t ε B : ℝ} (hm : 0 < m) (hτ : 0 < τ)
    (ht : 0 < t) (hε : 0 < ε) (hB : 0 ≤ B)
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (strength C L : ℝ) {n : ℕ} (q : Fin n → ScreeningRadius)
    (a : UnitTorus) (H : UnitTorusOperator) (hH : torusTranslateOperator a H = H)
    (mark : I → Bool) (left right : Bool) (i : I) (x : I × Bool → UnitTorus) :
    let μ := physicalScreeningProductLaw P L q
    let U := physicalScreeningOnProduct m hm
      (clampedScreeningInitial hB strength ε C (φ.sample W ε) (φ.measurable_sample W ε)) q
    let K := cutoffGreen m τ hm hτ
    let G := physicalMixedMarkedGeneratorSlots K H U.operator mark left right i
    physicalHeatCumulant μ ht G ((a+·) ∘ x) = physicalHeatCumulant μ ht G x := by
  intro μ U K G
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
  have hU₀ : U₀.reindex ξ hξ = clampedScreeningInitial hB strength ε C ξ hξ :=
    ScreeningPotentialSection.ext_value_bound rfl rfl
  have hU' : U'.reindex A₀ hA₀ = U := by
    change U'.reindex (Prod.map ξ id) _ = _
    rw [physicalScreeningOnProduct_reindex,hU₀]
  have hVEq (ω : Ω × (Fin n → UnitTorusCandidate)) : U'.operator (A₀ ω) = U.operator ω := by
    have h := congrArg (fun A : ScreeningPotentialSection (Ω × (Fin n → UnitTorusCandidate)) => A.operator ω) hU'
    change (U'.reindex A₀ hA₀).operator ω = U.operator ω at h
    rwa [U'.operator_reindex] at h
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
  have hVCov (mark : Bool) (ω : C(UnitTorus, ℂ) × (Fin n → UnitTorusCandidate)) :
      markedEffectiveChoice K (U'.operator (A ω)) mark = R (markedEffectiveChoice K (U'.operator ω) mark) := by
    have h := congrArg (fun S : ScreeningPotentialSection (C(UnitTorus, ℂ) × (Fin n → UnitTorusCandidate)) => S.operator ω) hUA
    change (U'.reindex A hA.measurable).operator ω = (U'.translate a).operator ω at h
    rw [U'.operator_reindex,U'.operator_translate] at h
    cases mark
    · change effectivePotential K (U'.operator (A ω)) = _
      rw [h,effectivePotential_translate a m τ hm hτ]
      rfl
    · change effectiveMarked K (U'.operator (A ω)) = _
      rw [h,effectiveMarked_translate a m τ hm hτ]
      rfl
  have hVm (mark : Bool) (f : UnitTorusL2) : Measurable (fun ω => markedEffectiveChoice K (U'.operator ω) mark f) := by
    cases mark
    · exact (U'.measurable_effectiveAction m τ hm hτ f).fst
    · exact (U'.measurable_effectiveAction m τ hm hτ f).snd.fst
  let G' := physicalMixedMarkedGeneratorSlots K H U'.operator mark left right i
  letI : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
  have hG' (j : I) (f : UnitTorusL2) : Measurable (fun ω => G' j ω f) := by
    by_cases hj : j=i
    · subst j
      simp only [G',physicalMixedMarkedGeneratorSlots,Function.update_self,ContinuousLinearMap.mul_apply]
      exact measurable_operator_apply_random _ (hVm left) (H.measurable.comp (hVm right f))
    · simp only [G',physicalMixedMarkedGeneratorSlots,Function.update_of_ne hj]
      exact hVm (mark j) f
  have hGV : (fun j => G' j ∘ A₀) = G := by
    funext j ω
    by_cases hj : j=i
    · subst j
      simp only [G,G',physicalMixedMarkedGeneratorSlots,Function.comp_apply,Function.update_self,hVEq]
    · simp only [G,G',physicalMixedMarkedGeneratorSlots,Function.comp_apply,Function.update_of_ne hj,hVEq]
  have hGCov (j : I) (ω : C(UnitTorus, ℂ) × (Fin n → UnitTorusCandidate)) :
      G' j (A ω) = R (G' j ω) := by
    by_cases hj : j=i
    · subst j
      simp only [G',physicalMixedMarkedGeneratorSlots,Function.update_self,hVCov,map_mul,hRH]
    · simp only [G',physicalMixedMarkedGeneratorSlots,Function.update_of_ne hj,hVCov]
  rw [← hGV,physicalHeatCumulant_comp_measurePreserving hA₀p ht G' hG',
    physicalHeatCumulant_comp_measurePreserving hA₀p ht G' hG']
  exact physicalHeatCumulant_eq_of_conjugate_sample hA ht G' hG' T (a+·)
    (physicalHeatVector_translate ht a) hGCov x

set_option maxHeartbeats 1300000 in
theorem physicalMixedMarkedGeneratorSlots_valid_translate {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    {P : Measure Ω} [IsProbabilityMeasure P] {m τ t ε B : ℝ} (hm : 0 < m) (hτ : 0 < τ)
    (ht : 0 < t) (hε : 0 < ε) (hB : 0 ≤ B)
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (strength C L : ℝ) {n : ℕ} (q : Fin n → ScreeningRadius)
    (a : UnitTorus) (H : UnitTorusOperator) (hH : torusTranslateOperator a H = H)
    (mark : I → Bool) (left right : Bool) (i : I) (x : I × Bool → UnitTorus) :
    let μ := physicalScreeningProductLaw P L q
    let U := physicalScreeningValidOnProduct hm
      (clampedScreeningInitial hB strength ε C (φ.sample W ε) (φ.measurable_sample W ε)) q
    let K := cutoffGreen m τ hm hτ
    let G := physicalMixedMarkedGeneratorSlots K H U.operator mark left right i
    physicalHeatCumulant μ ht G ((a+·) ∘ x) = physicalHeatCumulant μ ht G x := by
  intro μ U K G
  let U₀ := clampedScreeningInitial hB strength ε C (φ.sample W ε) (φ.measurable_sample W ε)
  let U' := physicalScreeningOnProduct m hm U₀ q
  let G' := physicalMixedMarkedGeneratorSlots K H U'.operator mark left right i
  have hU (ω : Ω × (Fin n → UnitTorusCandidate)) : U.operator ω = U'.operator (validScreeningSample ω) :=
    physicalScreeningValidOnProduct_operator hm U₀ q ω
  have hG : G = fun j => G' j ∘ validScreeningSample := by
    funext j ω
    by_cases hj : j=i
    · subst j
      simp only [G,G',physicalMixedMarkedGeneratorSlots,Function.comp_apply,Function.update_self,hU]
    · simp only [G,G',physicalMixedMarkedGeneratorSlots,Function.comp_apply,Function.update_of_ne hj,hU]
  rw [hG,physicalHeatCumulant_comp_validScreeningSample P L q ht G']
  exact physicalMixedMarkedGeneratorSlots_translate hm hτ ht hε hB φ W strength C L q a H hH mark left right i x

end FixedMass
