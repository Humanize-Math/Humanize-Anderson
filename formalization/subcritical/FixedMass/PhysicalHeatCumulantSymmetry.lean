import FixedMass.PhysicalHeatCumulant
import FixedMass.EffectiveScreeningLaw

/-! Stationarity and simultaneous reflection of the actual smoothed
ordinary and marked cumulants from v9, §3. -/

open Filter Function MeasureTheory PAM4D
open scoped BigOperators Classical InnerProductSpace FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem physicalHeatVector_translate {t : ℝ} (ht : 0 < t) (a x : UnitTorus) :
    torusTranslationIsometry a (physicalHeatVector ht x) = physicalHeatVector ht (a + x) := by
  have h : MeasurePreserving (fun z : UnitTorus ↦ z - a) volume volume := by
    simpa only [sub_eq_add_neg, MeasurableEquiv.coe_addRight] using
      (measurePreserving_add_right (volume : Measure UnitTorus) (-a))
  apply Lp.ext
  filter_upwards [torusTranslationIsometry_coe a (physicalHeatVector ht x),
    h.quasiMeasurePreserving.ae (eventuallyEq_physicalHeatVector ht x),
    eventuallyEq_physicalHeatVector ht (a + x)] with z hz h₁ h₂
  rw [hz, h₁, h₂, torusHeatKernel, torusHeatKernel]
  congr 2
  change x - (z - a) = (a + x) - z
  simp only [sub_eq_add_neg, neg_add_rev, neg_neg]
  ac_rfl

theorem physicalHeatVector_reflect {t : ℝ} (ht : 0 < t) (x : UnitTorus) :
    unitTorusReflectionIsometry (physicalHeatVector ht x) = physicalHeatVector ht (-x) := by
  apply Lp.ext
  filter_upwards [unitTorusReflectionIsometry_coe (physicalHeatVector ht x),
    measurePreserving_unitTorus_neg.quasiMeasurePreserving.ae (eventuallyEq_physicalHeatVector ht x),
    eventuallyEq_physicalHeatVector ht (-x)] with z hz h₁ h₂
  rw [hz, h₁, h₂, torusHeatKernel, torusHeatKernel]
  change (↑(compactTorusHeat4 1 t (x - -z)) : ℂ) = ↑(compactTorusHeat4 1 t (-x - z))
  rw [show -x - z = -(x - -z) by abel, compactTorusHeat4_even]

variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] {P : Measure Ω}
local instance : Fintype (Setoid I) := diagramPartitionsFintype I
local instance (p : Setoid I) : Fintype (Quotient p) := Fintype.ofFinite _

theorem uvOrderedCumulant_eq_of_joint_law (X Y : I → Ω → ℂ)
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hLaw : P.map (fun ω i ↦ X i ω) = P.map (fun ω i ↦ Y i ω)) :
    uvOrderedCumulant P X = uvOrderedCumulant P Y := by
  have hF : Measurable (fun ω i ↦ X i ω) := measurable_pi_lambda _ hX
  have hG : Measurable (fun ω i ↦ Y i ω) := measurable_pi_lambda _ hY
  have hBlock (p : Setoid I) (b : Quotient p) :
      (∫ ω, ∏ i : UVDependentBlock p b, X i.1 ω ∂P) =
        ∫ ω, ∏ i : UVDependentBlock p b, Y i.1 ω ∂P := by
    let F (z : I → ℂ) : ℂ := ∏ i : UVDependentBlock p b, z i.1
    have hF₀ : Measurable F := Finset.measurable_prod _ fun i _ ↦ measurable_pi_apply i.1
    calc
      _ = ∫ z, F z ∂(P.map (fun ω i ↦ X i ω)) := (integral_map hF.aemeasurable hF₀.aestronglyMeasurable).symm
      _ = ∫ z, F z ∂(P.map (fun ω i ↦ Y i ω)) := by rw [hLaw]
      _ = _ := integral_map hG.aemeasurable hF₀.aestronglyMeasurable
  unfold uvOrderedCumulant
  simp_rw [hBlock]

def physicalEffectiveCumulant {t : ℝ} (ht : 0 < t) (m τ : ℝ) (hm : 0 < m) (hτ : 0 < τ)
    (U : ScreeningPotentialSection Ω) (marked : I → Bool) (x : I × Bool → UnitTorus) : ℂ :=
  let K := cutoffGreen m τ hm hτ
  physicalHeatCumulant P ht (fun i ω ↦ if marked i then effectiveMarked K (U.operator ω)
    else effectivePotential K (U.operator ω)) x

private theorem physicalEffectiveCumulant_of_symmetry {t : ℝ} (ht : 0 < t)
    (m τ : ℝ) (hm : 0 < m) (hτ : 0 < τ) (U : ScreeningPotentialSection Ω)
    (T : UnitTorusL2 ≃ₗᵢ[ℂ] UnitTorusL2) (σ : UnitTorus → UnitTorus)
    (hT : ∀ x, T (physicalHeatVector ht x) = physicalHeatVector ht (σ x))
    (hK : unitTorusOperatorConjugation T (cutoffGreen m τ hm hτ) = cutoffGreen m τ hm hτ)
    (marked : I → Bool) (x : I × Bool → UnitTorus)
    (hLaw : P.map (fun ω i ↦ effectiveAction m τ hm hτ (unitTorusOperatorConjugation T (U.operator ω))
        (physicalHeatVector ht (σ (x (i, true))))) =
      P.map (fun ω i ↦ effectiveAction m τ hm hτ (U.operator ω) (physicalHeatVector ht (σ (x (i, true)))))) :
    physicalEffectiveCumulant (P := P) ht m τ hm hτ U marked (σ ∘ x) =
      physicalEffectiveCumulant (P := P) ht m τ hm hτ U marked x := by
  let f (i : I) := physicalHeatVector ht (σ (x (i, true)))
  let E (ω : Ω) (i : I) := effectiveAction m τ hm hτ (U.operator ω) (f i)
  let E' (ω : Ω) (i : I) := effectiveAction m τ hm hτ (unitTorusOperatorConjugation T (U.operator ω)) (f i)
  have hE : Measurable E := measurable_pi_lambda _ fun i ↦ U.measurable_effectiveAction m τ hm hτ (f i)
  have hE' : Measurable E' := measurable_pi_lambda _ fun i ↦
    U.measurable_effectiveAction_conjugation T m τ hm hτ hK (f i)
  let pick (i : I) (z : UnitTorusL2 × UnitTorusL2 × UnitTorusL2) := if marked i then z.2.1 else z.1
  let F (z : I → UnitTorusL2 × UnitTorusL2 × UnitTorusL2) (i : I) :=
    ⟪physicalHeatVector ht (σ (x (i, false))), pick i (z i)⟫_ℂ
  have hF : Measurable F := by
    refine measurable_pi_lambda _ fun i ↦ ?_
    have hPick : Measurable (pick i) := by
      cases h : marked i
      · simpa only [pick, h, Bool.false_eq_true, if_false] using
          (measurable_fst : Measurable (Prod.fst : UnitTorusL2 × UnitTorusL2 × UnitTorusL2 → UnitTorusL2))
      · simpa only [pick, h, if_true] using
          (measurable_fst.comp measurable_snd : Measurable (fun z : UnitTorusL2 × UnitTorusL2 × UnitTorusL2 ↦ z.2.1))
    exact continuous_const.inner (continuous_id (X := UnitTorusL2)) |>.measurable.comp
      (hPick.comp (measurable_pi_apply i))
  let X (i : I) (ω : Ω) := F (E ω) i
  let Y (i : I) (ω : Ω) := F (E' ω) i
  have hX (i : I) : Measurable (X i) := (measurable_pi_apply i).comp (hF.comp hE)
  have hY (i : I) : Measurable (Y i) := (measurable_pi_apply i).comp (hF.comp hE')
  have hMap : P.map (fun ω i ↦ X i ω) = P.map (fun ω i ↦ Y i ω) := by
    change P.map (F ∘ E) = P.map (F ∘ E')
    rw [← Measure.map_map hF hE, ← Measure.map_map hF hE', show P.map E' = P.map E from hLaw]
  have hy (i : I) : T.symm (f i) = physicalHeatVector ht (x (i, true)) := by
    change T.symm (physicalHeatVector ht (σ (x (i, true)))) = physicalHeatVector ht (x (i, true))
    rw [← hT, T.symm_apply_apply]
  have hLeft : X = fun i ω ↦ physicalHeatSmoothedKernel ht
      (if marked i then effectiveMarked (cutoffGreen m τ hm hτ) (U.operator ω)
        else effectivePotential (cutoffGreen m τ hm hτ) (U.operator ω))
      (σ (x (i, false)), σ (x (i, true))) := by
    funext i ω
    cases h : marked i <;> simp [X, F, E, f, pick, h, effectiveAction, physicalHeatSmoothedKernel]
  have hRight : Y = fun i ω ↦ physicalHeatSmoothedKernel ht
      (if marked i then effectiveMarked (cutoffGreen m τ hm hτ) (U.operator ω)
        else effectivePotential (cutoffGreen m τ hm hτ) (U.operator ω)) (x (i, false), x (i, true)) := by
    funext i ω
    simp only [Y, F, E', effectiveAction_conjugation T m τ hm hτ hK, hy, ← hT, Prod.map_apply]
    cases h : marked i <;> simp [pick, h, effectiveAction, physicalHeatSmoothedKernel, T.inner_map_map]
  have h := uvOrderedCumulant_eq_of_joint_law X Y hX hY hMap
  rw [hLeft, hRight] at h
  exact h

variable [IsProbabilityMeasure P]

set_option maxHeartbeats 850000 in
theorem law_physicalEffectiveHeatKernel_translate {I : Type*} {t B ε : ℝ} (ht : 0 < t)
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (m τ : ℝ) (hm : 0 < m) (hτ : 0 < τ) (hB : 0 ≤ B) (hε : 0 < ε)
    (strength C L : ℝ) {n : ℕ} (q : Fin n → ScreeningRadius) (x y : I → UnitTorus) (a : UnitTorus) :
    let μ := physicalScreeningProductLaw P L q
    let U := physicalScreeningOnProduct m hm (clampedScreeningInitial hB strength ε C
      (φ.sample W ε) (φ.measurable_sample W ε)) q
    let V (p : Ω × (Fin n → UnitTorusCandidate)) := effectivePotential (cutoffGreen m τ hm hτ) (U.operator p)
    μ.map (fun p i ↦ physicalHeatSmoothedKernel ht (V p) (a + x i, a + y i)) =
      μ.map (fun p i ↦ physicalHeatSmoothedKernel ht (V p) (x i, y i)) := by
  intro μ U V
  let T := torusTranslationIsometry a
  let f (i : I) := physicalHeatVector ht (a + y i)
  let g (i : I) := physicalHeatVector ht (a + x i)
  let F (p : Ω × (Fin n → UnitTorusCandidate)) (i : I) := effectiveAction m τ hm hτ (U.operator p) (f i)
  let G (p : Ω × (Fin n → UnitTorusCandidate)) (i : I) :=
    effectiveAction m τ hm hτ (torusTranslateOperator a (U.operator p)) (f i)
  let J (z : I → UnitTorusL2 × UnitTorusL2 × UnitTorusL2) (i : I) := ⟪g i, (z i).1⟫_ℂ
  have hK : unitTorusOperatorConjugation T (cutoffGreen m τ hm hτ) = cutoffGreen m τ hm hτ := by
    rw [show T = torusTranslationIsometry a from rfl, unitTorusOperatorConjugation_translate, torusTranslateOperator_cutoffGreen]
  have hF : Measurable F := measurable_pi_lambda _ fun i ↦ U.measurable_effectiveAction m τ hm hτ (f i)
  have hG : Measurable G := measurable_pi_lambda _ fun i ↦ by
    simpa only [T, unitTorusOperatorConjugation_translate] using
      U.measurable_effectiveAction_conjugation T m τ hm hτ hK (f i)
  have hJ : Measurable J := measurable_pi_lambda _ fun i ↦ ((innerSL ℂ (g i)).measurable.comp
    (measurable_fst.comp (measurable_pi_apply i)))
  have hEq : μ.map G = μ.map F :=
    law_physicalEffectiveScreening_translate φ W m τ hm hτ hB hε strength C L q a f
  have h := congrArg (Measure.map J) hEq
  rw [Measure.map_map hJ hG, Measure.map_map hJ hF] at h
  have hRight : J ∘ F = fun p i ↦ physicalHeatSmoothedKernel ht (V p) (a + x i, a + y i) := rfl
  have hLeft : J ∘ G = fun p i ↦ physicalHeatSmoothedKernel ht (V p) (x i, y i) := by
    funext p i
    have hf : T.symm (f i) = physicalHeatVector ht (y i) := by
      change T.symm (physicalHeatVector ht (a + y i)) = _
      rw [← physicalHeatVector_translate ht a, T.symm_apply_apply]
    change ⟪g i, (effectiveAction m τ hm hτ (torusTranslateOperator a (U.operator p)) (f i)).1⟫_ℂ = _
    rw [← unitTorusOperatorConjugation_translate, effectiveAction_conjugation _ m τ hm hτ hK, hf]
    change ⟪physicalHeatVector ht (a + x i), T (effectivePotential (cutoffGreen m τ hm hτ) (U.operator p)
      (physicalHeatVector ht (y i)))⟫_ℂ = _
    rw [← physicalHeatVector_translate ht a, T.inner_map_map]
    rfl
  rw [hLeft, hRight] at h
  exact h.symm

theorem physicalEffectiveCumulant_translate {t B ε : ℝ} (ht : 0 < t)
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (m τ : ℝ) (hm : 0 < m) (hτ : 0 < τ) (hB : 0 ≤ B) (hε : 0 < ε)
    (strength counterterm L : ℝ) {n : ℕ} (q : Fin n → ScreeningRadius)
    (marked : I → Bool) (x : I × Bool → UnitTorus) (a : UnitTorus) :
    let μ := physicalScreeningProductLaw P L q
    let U := physicalScreeningOnProduct m hm (clampedScreeningInitial hB strength ε counterterm
      (φ.sample W ε) (φ.measurable_sample W ε)) q
    physicalEffectiveCumulant (P := μ) ht m τ hm hτ U marked ((a + ·) ∘ x) =
      physicalEffectiveCumulant (P := μ) ht m τ hm hτ U marked x := by
  dsimp only
  refine physicalEffectiveCumulant_of_symmetry ht m τ hm hτ _ (torusTranslationIsometry a)
    (a + ·) (physicalHeatVector_translate ht a) ?_ marked x ?_
  · rw [unitTorusOperatorConjugation_translate, torusTranslateOperator_cutoffGreen]
  · simpa only [unitTorusOperatorConjugation_translate] using
      law_physicalEffectiveScreening_translate φ W m τ hm hτ hB hε strength counterterm L q a
        (fun i ↦ physicalHeatVector ht (a + x (i, true)))

theorem physicalEffectiveCumulant_reflect {t B ε : ℝ} (ht : 0 < t)
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (m τ : ℝ) (hm : 0 < m) (hτ : 0 < τ) (hB : 0 ≤ B) (hε : 0 < ε)
    (strength counterterm L : ℝ) {n : ℕ} (q : Fin n → ScreeningRadius)
    (marked : I → Bool) (x : I × Bool → UnitTorus) :
    let μ := physicalScreeningProductLaw P L q
    let U := physicalScreeningOnProduct m hm (clampedScreeningInitial hB strength ε counterterm
      (φ.sample W ε) (φ.measurable_sample W ε)) q
    physicalEffectiveCumulant (P := μ) ht m τ hm hτ U marked (Neg.neg ∘ x) =
      physicalEffectiveCumulant (P := μ) ht m τ hm hτ U marked x := by
  dsimp only
  refine physicalEffectiveCumulant_of_symmetry ht m τ hm hτ _ unitTorusReflectionIsometry
    Neg.neg (physicalHeatVector_reflect ht) ?_ marked x ?_
  · rw [unitTorusOperatorConjugation_reflect, torusReflectOperator_cutoffGreen]
  · simpa only [unitTorusOperatorConjugation_reflect] using
      law_physicalEffectiveScreening_reflect φ W m τ hm hτ hB hε strength counterterm L q
        (fun i ↦ physicalHeatVector ht (-x (i, true)))

theorem physicalEffectiveCumulant_eq_anchored {t B ε : ℝ} (ht : 0 < t)
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (m τ : ℝ) (hm : 0 < m) (hτ : 0 < τ) (hB : 0 ≤ B) (hε : 0 < ε)
    (strength counterterm L : ℝ) {n : ℕ} (q : Fin n → ScreeningRadius)
    (marked : I → Bool) (x : I × Bool → UnitTorus) (anchor : I × Bool) :
    let μ := physicalScreeningProductLaw P L q
    let U := physicalScreeningOnProduct m hm (clampedScreeningInitial hB strength ε counterterm
      (φ.sample W ε) (φ.measurable_sample W ε)) q
    physicalEffectiveCumulant (P := μ) ht m τ hm hτ U marked x =
      physicalEffectiveCumulant (P := μ) ht m τ hm hτ U marked (fun i ↦ x i - x anchor) := by
  simpa only [comp_apply, sub_eq_add_neg, add_comm] using
    (physicalEffectiveCumulant_translate ht φ W m τ hm hτ hB hε strength counterterm L q marked x (-x anchor)).symm

end FixedMass
