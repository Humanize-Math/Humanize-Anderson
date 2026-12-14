import FixedMass.PhysicalCoarsePointPrefix
import FixedMass.PhysicalHeatCumulantSymmetry

/-! Joint stationarity of different heat probes of different prefixes
of one marked screening configuration. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass InnerProductSpace

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2600000 in
theorem law_physicalPrefixHeatPoint_translate
    {Ω I : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m B ε : ℝ} (hm : 0 < m) (hB : 0 ≤ B) (hε : 0 < ε)
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (strength C L : ℝ) {n : ℕ} (q : Fin n → ScreeningRadius)
    (j : I → ℕ) (hj : ∀ i, j i ≤ n) (ρ t : I → ℝ) (hρ : ∀ i, 0 < ρ i) (ht : ∀ i, 0 < t i)
    (x y : I → UnitTorus) (a : UnitTorus) :
    let ξ := φ.sample W ε
    let U₀ := clampedScreeningInitial hB strength ε C ξ (φ.measurable_sample W ε)
    let μ := physicalScreeningProductLaw P L q
    let V (i : I) (ω : Ω × (Fin n → UnitTorusCandidate)) :=
      effectivePotential (cutoffGreen m ((ρ i)^2) hm (pow_pos (hρ i) 2))
        ((physicalScreeningOnSchedulePrefix m hm U₀ q (hj i)).operator ω)
    μ.map (fun p i ↦ physicalHeatSmoothedKernel (ht i) (V i p) (a+x i,a+y i)) =
      μ.map (fun p i ↦ physicalHeatSmoothedKernel (ht i) (V i p) (x i,y i)) := by
  intro ξ U₀ μ V
  let Ξ := C(UnitTorus, ℂ)
  let F : Ω × (Fin n → UnitTorusCandidate) → Ξ × (Fin n → UnitTorusCandidate) := Prod.map ξ id
  have hξ : Measurable ξ := φ.measurable_sample W ε
  have hF : Measurable F := hξ.prodMap measurable_id
  let ν₀ := P.map ξ
  let ν := physicalScreeningProductLaw ν₀ L q
  letI : IsProbabilityMeasure ν₀ := isProbabilityMeasure_map hξ.aemeasurable
  have hMF : MeasurePreserving F μ ν := by
    refine ⟨hF,?_⟩
    change (physicalScreeningProductLaw P L q).map (Prod.map ξ id) = _
    rw [physicalScreeningProductLaw,← Measure.map_prod_map _ _ hξ measurable_id,Measure.map_id]
    rfl
  let b (u : Ξ) := u.comp ⟨(·-a),continuous_id.sub continuous_const⟩
  have hb : MeasurePreserving b ν₀ ν₀ := φ.measurePreserving_sample_translate W hε a
  let G := mapScreeningSamples (n := n) b (a+·)
  have hMG : MeasurePreserving G ν ν :=
    measurePreserving_mapScreeningSamples L q hb (measurePreserving_add_left volume a)
  let Z₀ := canonicalClampedScreeningInitial hB strength ε C
  let Z (i : I) := physicalScreeningOnSchedulePrefix m hm Z₀ q (hj i)
  let K (i : I) := cutoffGreen m ((ρ i)^2) hm (pow_pos (hρ i) 2)
  let Y (i : I) (p : Ξ × (Fin n → UnitTorusCandidate)) := effectivePotential (K i) ((Z i).operator p)
  have hBase : Z₀.reindex ξ hξ = U₀ := ScreeningPotentialSection.ext_value_bound rfl rfl
  have hTranslateBase : Z₀.reindex b hb.measurable = Z₀.translate a :=
    ScreeningPotentialSection.ext_value_bound rfl rfl
  have hOp (i : I) (p : Ω × (Fin n → UnitTorusCandidate)) : (Z i).operator (F p) =
      (physicalScreeningOnSchedulePrefix m hm U₀ q (hj i)).operator p := by
    let q' := q ∘ Fin.castLE (hj i)
    let E := physicalScreeningOnProduct m hm Z₀ q'
    have h := physicalScreeningOnProduct_reindex m hm Z₀ q' ξ hξ
    rw [hBase] at h
    have hv : screeningPrefixView (hj i) (F p) = Prod.map ξ id (screeningPrefixView (hj i) p) := rfl
    change (Z i).operator (F p) = _
    rw [physicalScreeningOnSchedulePrefix_operator,physicalScreeningOnSchedulePrefix_operator]
    change E.operator (screeningPrefixView (hj i) (F p)) =
      (physicalScreeningOnProduct m hm U₀ q').operator (screeningPrefixView (hj i) p)
    rw [hv,← E.operator_reindex (Prod.map ξ id) (hξ.prodMap measurable_id),h]
  have hTrans (i : I) (p : Ξ × (Fin n → UnitTorusCandidate)) :
      (Z i).operator (G p) = torusTranslateOperator a ((Z i).operator p) := by
    let q' := q ∘ Fin.castLE (hj i)
    let E := physicalScreeningOnProduct m hm Z₀ q'
    let G' := mapScreeningSamples (n := j i) b (a+·)
    have h := physicalScreeningOnProduct_translate m hm Z₀ q' a b hb.measurable hTranslateBase
    have hv : screeningPrefixView (hj i) (G p) = G' (screeningPrefixView (hj i) p) := rfl
    rw [physicalScreeningOnSchedulePrefix_operator,physicalScreeningOnSchedulePrefix_operator]
    change E.operator (screeningPrefixView (hj i) (G p)) =
      torusTranslateOperator a (E.operator (screeningPrefixView (hj i) p))
    rw [hv,← E.operator_reindex G' _,h,E.operator_translate]
  let A (p : Ξ × (Fin n → UnitTorusCandidate)) (i : I) := physicalHeatSmoothedKernel (ht i) (Y i p) (x i,y i)
  let B' (p : Ξ × (Fin n → UnitTorusCandidate)) (i : I) :=
    physicalHeatSmoothedKernel (ht i) (Y i p) (a+x i,a+y i)
  have hmY (i : I) (f : UnitTorusL2) : Measurable (fun p ↦ Y i p f) :=
    ((Z i).measurable_effectiveAction m ((ρ i)^2) hm _ f).fst
  have hA : Measurable A := measurable_pi_lambda _ fun i ↦
    (innerSL ℂ (physicalHeatVector (ht i) (x i))).measurable.comp
      (hmY i (physicalHeatVector (ht i) (y i)))
  have hB' : Measurable B' := measurable_pi_lambda _ fun i ↦
    (innerSL ℂ (physicalHeatVector (ht i) (a+x i))).measurable.comp
      (hmY i (physicalHeatVector (ht i) (a+y i)))
  have hEq : B' ∘ G = A := by
    funext p i
    change ⟪physicalHeatVector (ht i) (a+x i),Y i (G p) (physicalHeatVector (ht i) (a+y i))⟫_ℂ = _
    have hK : unitTorusOperatorConjugation (torusTranslationIsometry a) (K i) = K i := by
      rw [unitTorusOperatorConjugation_translate,torusTranslateOperator_cutoffGreen]
    have hY : Y i (G p) = unitTorusOperatorConjugation (torusTranslationIsometry a) (Y i p) := by
      change effectivePotential (K i) ((Z i).operator (G p)) = _
      rw [hTrans,← unitTorusOperatorConjugation_translate,
        effectivePotential_conjugation (torusTranslationIsometry a) hK]
    rw [hY,← physicalHeatVector_translate (ht i) a,← physicalHeatVector_translate (ht i) a,
      unitTorusOperatorConjugation_apply,(torusTranslationIsometry a).symm_apply_apply,
      (torusTranslationIsometry a).inner_map_map]
    rfl
  have hLaw : ν.map B' = ν.map A := by rw [← hEq,← Measure.map_map hB' hMG.measurable,hMG.map_eq]
  have hYF (i : I) (p : Ω × (Fin n → UnitTorusCandidate)) : Y i (F p) = V i p :=
    congrArg (effectivePotential (K i)) (hOp i p)
  have hA' : A ∘ F = fun p i ↦ physicalHeatSmoothedKernel (ht i) (V i p) (x i,y i) := by
    funext p i
    exact congrArg (fun U ↦ physicalHeatSmoothedKernel (ht i) U (x i,y i)) (hYF i p)
  have hB'' : B' ∘ F = fun p i ↦ physicalHeatSmoothedKernel (ht i) (V i p) (a+x i,a+y i) := by
    funext p i
    exact congrArg (fun U ↦ physicalHeatSmoothedKernel (ht i) U (a+x i,a+y i)) (hYF i p)
  rw [← hA',← hB'',← Measure.map_map hA hF,← Measure.map_map hB' hF,hMF.map_eq]
  exact hLaw

end FixedMass
