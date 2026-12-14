import FixedMass.EffectiveSymmetry

/-! Joint symmetry of the effective fields evaluated along the
physical marked screening path. -/

open Function MeasureTheory PAM4D
open scoped ContinuousMap FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- Read the effective potential, marked kernel, and screened inverse
on the same vector and in the same realization. -/
def effectiveAction (m τ : ℝ) (hm : 0 < m) (hτ : 0 < τ) (U : UnitTorusOperator)
    (f : UnitTorusL2) : UnitTorusL2 × UnitTorusL2 × UnitTorusL2 :=
  let K := cutoffGreen m τ hm hτ
  (effectivePotential K U f, effectiveMarked K U f, screenedInverse m τ hm hτ U f)

theorem effectiveAction_conjugation (T : UnitTorusL2 ≃ₗᵢ[ℂ] UnitTorusL2)
    (m τ : ℝ) (hm : 0 < m) (hτ : 0 < τ)
    (hK : unitTorusOperatorConjugation T (cutoffGreen m τ hm hτ) = cutoffGreen m τ hm hτ)
    (U : UnitTorusOperator) (f : UnitTorusL2) :
    effectiveAction m τ hm hτ (unitTorusOperatorConjugation T U) f =
      Prod.map T (Prod.map T T) (effectiveAction m τ hm hτ U (T.symm f)) := by
  simp only [effectiveAction, effectivePotential_conjugation T hK,
    effectiveMarked_conjugation T hK, screenedInverse_conjugation T m τ hm hτ hK,
    unitTorusOperatorConjugation_apply, Prod.map_apply]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem ScreeningPotentialSection.measurable_effectiveAction (U : ScreeningPotentialSection Ω)
    (m τ : ℝ) (hm : 0 < m) (hτ : 0 < τ) (f : UnitTorusL2) :
    Measurable (fun ω ↦ effectiveAction m τ hm hτ (U.operator ω) f) := by
  have hR := measurable_screenedInverse_of_apply U.operator U.bound_nonneg U.operator_norm_le
    U.operator_measurable m τ hm hτ
  exact (measurable_effectivePotential_total_apply U.operator U.bound_nonneg U.operator_norm_le
    U.operator_measurable m τ hm hτ f).prodMk
    ((measurable_effectiveMarked_total_apply U.operator U.bound_nonneg U.operator_norm_le
      U.operator_measurable m τ hm hτ f).prodMk (hR.apply_continuousLinearMap f))

private theorem law_effectiveAction_of_path_symmetry (U : ScreeningPotentialSection Ω)
    (m τ : ℝ) (hm : 0 < m) (hτ : 0 < τ) {I : Type*} (f : I → UnitTorusL2)
    {q : Ω → Ω} (hq : MeasurePreserving q P P) (C : UnitTorusOperator → UnitTorusOperator)
    (hEq : ∀ ω, U.operator (q ω) = C (U.operator ω)) :
    P.map (fun ω i ↦ effectiveAction m τ hm hτ (C (U.operator ω)) (f i)) =
      P.map (fun ω i ↦ effectiveAction m τ hm hτ (U.operator ω) (f i)) := by
  let F (ω : Ω) (i : I) := effectiveAction m τ hm hτ (U.operator ω) (f i)
  have hF : Measurable F := measurable_pi_lambda _ fun i ↦ U.measurable_effectiveAction m τ hm hτ (f i)
  have hPoint : F ∘ q = (fun ω i ↦ effectiveAction m τ hm hτ (C (U.operator ω)) (f i)) := by
    funext ω i
    change effectiveAction m τ hm hτ (U.operator (q ω)) (f i) = _
    rw [hEq]
  rw [← hPoint, ← Measure.map_map hF hq.measurable, hq.map_eq]

private theorem law_canonicalEffectiveScreening_of_productSymmetry
    [IsProbabilityMeasure P] (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (m τ : ℝ) (hm : 0 < m) (hτ : 0 < τ) {B ε : ℝ} (hB : 0 ≤ B)
    (strength counterterm L : ℝ) {n : ℕ} (q : Fin n → ScreeningRadius)
    {I : Type*} (f : I → UnitTorusL2)
    (b : C(UnitTorus, ℂ) → C(UnitTorus, ℂ)) (s : UnitTorus → UnitTorus)
    (hb : MeasurePreserving b (P.map (φ.sample W ε)) (P.map (φ.sample W ε)))
    (hs : MeasurePreserving s (volume : Measure UnitTorus) volume)
    (C : UnitTorusOperator → UnitTorusOperator)
    (hEq : ∀ p,
      (physicalScreeningOnProduct m hm
        (canonicalClampedScreeningInitial hB strength ε counterterm) q).operator
          (mapScreeningSamples b s p) =
        C ((physicalScreeningOnProduct m hm
          (canonicalClampedScreeningInitial hB strength ε counterterm) q).operator p)) :
    let μ := physicalScreeningProductLaw (P.map (φ.sample W ε)) L q
    let U := physicalScreeningOnProduct m hm
      (canonicalClampedScreeningInitial hB strength ε counterterm) q
    μ.map (fun p i ↦ effectiveAction m τ hm hτ (C (U.operator p)) (f i)) =
      μ.map (fun p i ↦ effectiveAction m τ hm hτ (U.operator p) (f i)) := by
  letI : IsProbabilityMeasure (P.map (φ.sample W ε)) :=
    isProbabilityMeasure_map (φ.measurable_sample W ε).aemeasurable
  exact law_effectiveAction_of_path_symmetry _ m τ hm hτ f
    (measurePreserving_mapScreeningSamples L q hb hs) C hEq

theorem law_canonicalEffectiveScreening_translate [IsProbabilityMeasure P] (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (m τ : ℝ) (hm : 0 < m) (hτ : 0 < τ) {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 < ε)
    (strength counterterm L : ℝ) {n : ℕ} (q : Fin n → ScreeningRadius) (a : UnitTorus)
    {I : Type*} (f : I → UnitTorusL2) :
    let μ := physicalScreeningProductLaw (P.map (φ.sample W ε)) L q
    let U := physicalScreeningOnProduct m hm
      (canonicalClampedScreeningInitial hB strength ε counterterm) q
    μ.map (fun p i ↦ effectiveAction m τ hm hτ (torusTranslateOperator a (U.operator p)) (f i)) =
      μ.map (fun p i ↦ effectiveAction m τ hm hτ (U.operator p) (f i)) := by
  let μ₀ := P.map (φ.sample W ε)
  letI : IsProbabilityMeasure μ₀ := isProbabilityMeasure_map (φ.measurable_sample W ε).aemeasurable
  let b (u : C(UnitTorus, ℂ)) := u.comp ⟨(· - a), continuous_id.sub continuous_const⟩
  have hb : MeasurePreserving b μ₀ μ₀ := φ.measurePreserving_sample_translate W hε a
  have hs : MeasurePreserving (a + ·) (volume : Measure UnitTorus) volume :=
    measurePreserving_add_left volume a
  apply law_canonicalEffectiveScreening_of_productSymmetry φ W m τ hm hτ hB strength counterterm
    L q f b (a + ·) hb hs (torusTranslateOperator a)
  let U₀ := canonicalClampedScreeningInitial hB strength ε counterterm
  let U := physicalScreeningOnProduct m hm U₀ q
  let F := mapScreeningSamples (n := n) b (a + ·)
  have hF := measurePreserving_mapScreeningSamples L q hb hs
  have hU₀ : U₀.reindex b hb.measurable = U₀.translate a :=
    ScreeningPotentialSection.ext_value_bound rfl rfl
  have hU : U.reindex F hF.measurable = U.translate a :=
    physicalScreeningOnProduct_translate m hm U₀ q a b hb.measurable hU₀
  intro p
  change U.operator (F p) = torusTranslateOperator a (U.operator p)
  rw [← U.operator_reindex F hF.measurable, hU, U.operator_translate]

theorem law_canonicalEffectiveScreening_reflect [IsProbabilityMeasure P] (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (m τ : ℝ) (hm : 0 < m) (hτ : 0 < τ) {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 < ε)
    (strength counterterm L : ℝ) {n : ℕ} (q : Fin n → ScreeningRadius)
    {I : Type*} (f : I → UnitTorusL2) :
    let μ := physicalScreeningProductLaw (P.map (φ.sample W ε)) L q
    let U := physicalScreeningOnProduct m hm
      (canonicalClampedScreeningInitial hB strength ε counterterm) q
    μ.map (fun p i ↦ effectiveAction m τ hm hτ (torusReflectOperator (U.operator p)) (f i)) =
      μ.map (fun p i ↦ effectiveAction m τ hm hτ (U.operator p) (f i)) := by
  let μ₀ := P.map (φ.sample W ε)
  letI : IsProbabilityMeasure μ₀ := isProbabilityMeasure_map (φ.measurable_sample W ε).aemeasurable
  let b (u : C(UnitTorus, ℂ)) := u.comp ⟨Neg.neg, continuous_neg⟩
  have hb : MeasurePreserving b μ₀ μ₀ := φ.measurePreserving_sample_reflect W hε
  apply law_canonicalEffectiveScreening_of_productSymmetry φ W m τ hm hτ hB strength counterterm
    L q f b Neg.neg hb measurePreserving_unitTorus_neg torusReflectOperator
  let U₀ := canonicalClampedScreeningInitial hB strength ε counterterm
  let U := physicalScreeningOnProduct m hm U₀ q
  let F := mapScreeningSamples (n := n) b Neg.neg
  have hF := measurePreserving_mapScreeningSamples L q hb measurePreserving_unitTorus_neg
  have hU₀ : U₀.reindex b hb.measurable = U₀.reflect :=
    ScreeningPotentialSection.ext_value_bound rfl rfl
  have hU : U.reindex F hF.measurable = U.reflect :=
    physicalScreeningOnProduct_reflect m hm U₀ q b hb.measurable hU₀
  intro p
  change U.operator (F p) = torusReflectOperator (U.operator p)
  rw [← U.operator_reindex F hF.measurable, hU, U.operator_reflect]

private theorem law_physicalScreening_map_eq_canonical [IsProbabilityMeasure P]
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (m : ℝ) (hm : 0 < m) {B ε : ℝ} (hB : 0 ≤ B)
    (strength counterterm L : ℝ) {n : ℕ} (q : Fin n → ScreeningRadius)
    {Y : Type*} [MeasurableSpace Y] (G : UnitTorusOperator → Y)
    (hG : Measurable fun p ↦ G ((physicalScreeningOnProduct m hm
      (canonicalClampedScreeningInitial hB strength ε counterterm) q).operator p)) :
    let ξ := φ.sample W ε
    let μ := physicalScreeningProductLaw P L q
    let U := physicalScreeningOnProduct m hm
      (clampedScreeningInitial hB strength ε counterterm ξ (φ.measurable_sample W ε)) q
    let ν := physicalScreeningProductLaw (P.map ξ) L q
    let V := physicalScreeningOnProduct m hm (canonicalClampedScreeningInitial hB strength ε counterterm) q
    μ.map (fun p ↦ G (U.operator p)) = ν.map (fun p ↦ G (V.operator p)) := by
  let ξ := φ.sample W ε
  have hξ : Measurable ξ := φ.measurable_sample W ε
  let T (p : Ω × (Fin n → UnitTorusCandidate)) := (ξ p.1,p.2)
  have hT : Measurable T := hξ.prodMap measurable_id
  let V₀ := canonicalClampedScreeningInitial hB strength ε counterterm
  let V := physicalScreeningOnProduct m hm V₀ q
  let U₀ := clampedScreeningInitial hB strength ε counterterm ξ hξ
  let U := physicalScreeningOnProduct m hm U₀ q
  let μ := physicalScreeningProductLaw P L q
  let ν := physicalScreeningProductLaw (P.map ξ) L q
  have hU₀ : V₀.reindex ξ hξ = U₀ := ScreeningPotentialSection.ext_value_bound rfl rfl
  have hU : V.reindex T hT = U := by
    change V.reindex (Prod.map ξ id) _ = U
    rw [physicalScreeningOnProduct_reindex, hU₀]
  have hMap : μ.map T = ν := by
    change (physicalScreeningProductLaw P L q).map (Prod.map ξ id) = _
    rw [physicalScreeningProductLaw, ← Measure.map_prod_map _ _ hξ measurable_id,
      Measure.map_id]
    rfl
  have hPoint (p : Ω × (Fin n → UnitTorusCandidate)) : V.operator (T p) = U.operator p := by
    rw [← V.operator_reindex T hT, hU]
  change μ.map (fun p ↦ G (U.operator p)) = ν.map (fun p ↦ G (V.operator p))
  simp_rw [← hPoint]
  change μ.map ((fun p ↦ G (V.operator p)) ∘ T) = _
  rw [← Measure.map_map hG hT, hMap]

theorem ScreeningPotentialSection.measurable_effectiveAction_conjugation
    (U : ScreeningPotentialSection Ω) (T : UnitTorusL2 ≃ₗᵢ[ℂ] UnitTorusL2)
    (m τ : ℝ) (hm : 0 < m) (hτ : 0 < τ)
    (hK : unitTorusOperatorConjugation T (cutoffGreen m τ hm hτ) = cutoffGreen m τ hm hτ)
    (f : UnitTorusL2) :
    Measurable (fun ω ↦ effectiveAction m τ hm hτ (unitTorusOperatorConjugation T (U.operator ω)) f) := by
  simp_rw [effectiveAction_conjugation T m τ hm hτ hK]
  have hT := T.continuous.measurable
  exact (hT.prodMap (hT.prodMap hT)).comp (U.measurable_effectiveAction m τ hm hτ (T.symm f))

/-- Joint translation invariance of (V,J,R) on the original
white-noise and Poisson product probability space. -/
theorem law_physicalEffectiveScreening_translate [IsProbabilityMeasure P]
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (m τ : ℝ) (hm : 0 < m) (hτ : 0 < τ) {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 < ε)
    (strength counterterm L : ℝ) {n : ℕ} (q : Fin n → ScreeningRadius) (a : UnitTorus)
    {I : Type*} (f : I → UnitTorusL2) :
    let ξ := φ.sample W ε
    let μ := physicalScreeningProductLaw P L q
    let U := physicalScreeningOnProduct m hm
      (clampedScreeningInitial hB strength ε counterterm ξ (φ.measurable_sample W ε)) q
    μ.map (fun p i ↦ effectiveAction m τ hm hτ (torusTranslateOperator a (U.operator p)) (f i)) =
      μ.map (fun p i ↦ effectiveAction m τ hm hτ (U.operator p) (f i)) := by
  let V := physicalScreeningOnProduct m hm (canonicalClampedScreeningInitial hB strength ε counterterm) q
  have h₀ : Measurable (fun p i ↦ effectiveAction m τ hm hτ (V.operator p) (f i)) :=
    measurable_pi_lambda _ fun i ↦ V.measurable_effectiveAction m τ hm hτ (f i)
  have h₁ : Measurable (fun p i ↦ effectiveAction m τ hm hτ (torusTranslateOperator a (V.operator p)) (f i)) :=
    measurable_pi_lambda _ fun i ↦
      V.measurable_effectiveAction_conjugation (torusTranslationIsometry a) m τ hm hτ
        (torusTranslateOperator_cutoffGreen a m τ hm hτ) (f i)
  dsimp only
  rw [law_physicalScreening_map_eq_canonical φ W m hm hB strength counterterm L q
    (fun U i ↦ effectiveAction m τ hm hτ (torusTranslateOperator a U) (f i)) h₁,
    law_physicalScreening_map_eq_canonical φ W m hm hB strength counterterm L q
      (fun U i ↦ effectiveAction m τ hm hτ U (f i)) h₀]
  exact law_canonicalEffectiveScreening_translate φ W m τ hm hτ hB hε strength counterterm L q a f

/-- Joint simultaneous reflection invariance of (V,J,R) on the
original white-noise and Poisson product probability space. -/
theorem law_physicalEffectiveScreening_reflect [IsProbabilityMeasure P]
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (m τ : ℝ) (hm : 0 < m) (hτ : 0 < τ) {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 < ε)
    (strength counterterm L : ℝ) {n : ℕ} (q : Fin n → ScreeningRadius)
    {I : Type*} (f : I → UnitTorusL2) :
    let ξ := φ.sample W ε
    let μ := physicalScreeningProductLaw P L q
    let U := physicalScreeningOnProduct m hm
      (clampedScreeningInitial hB strength ε counterterm ξ (φ.measurable_sample W ε)) q
    μ.map (fun p i ↦ effectiveAction m τ hm hτ (torusReflectOperator (U.operator p)) (f i)) =
      μ.map (fun p i ↦ effectiveAction m τ hm hτ (U.operator p) (f i)) := by
  let V := physicalScreeningOnProduct m hm (canonicalClampedScreeningInitial hB strength ε counterterm) q
  have h₀ : Measurable (fun p i ↦ effectiveAction m τ hm hτ (V.operator p) (f i)) :=
    measurable_pi_lambda _ fun i ↦ V.measurable_effectiveAction m τ hm hτ (f i)
  have hK : unitTorusOperatorConjugation unitTorusReflectionIsometry (cutoffGreen m τ hm hτ) =
      cutoffGreen m τ hm hτ :=
    (unitTorusOperatorConjugation_reflect _).trans (torusReflectOperator_cutoffGreen m τ hm hτ)
  have h₁ : Measurable (fun p i ↦ effectiveAction m τ hm hτ (torusReflectOperator (V.operator p)) (f i)) := by
    simp_rw [← unitTorusOperatorConjugation_reflect]
    exact measurable_pi_lambda _ fun i ↦
      V.measurable_effectiveAction_conjugation unitTorusReflectionIsometry m τ hm hτ hK (f i)
  dsimp only
  rw [law_physicalScreening_map_eq_canonical φ W m hm hB strength counterterm L q
    (fun U i ↦ effectiveAction m τ hm hτ (torusReflectOperator U) (f i)) h₁,
    law_physicalScreening_map_eq_canonical φ W m hm hB strength counterterm L q
      (fun U i ↦ effectiveAction m τ hm hτ U (f i)) h₀]
  exact law_canonicalEffectiveScreening_reflect φ W m τ hm hτ hB hε strength counterterm L q f

end FixedMass
