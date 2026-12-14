import FixedMass.ScreeningValidMarks
import FixedMass.ScreeningPathLaw
import FixedMass.PhysicalHeatCumulant
import FixedMass.KernelVarianceIntegral
import FixedMass.PhysicalGeneratorSymmetry

/-! Cumulants are unchanged when Poisson marks are completed by a
valid representative off the support of the experiment. -/

open Function MeasureTheory PAM4D
open scoped FixedMass Classical

noncomputable section
namespace FixedMass

local instance physicalCumulantValidMarksUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def physicalScreeningValidOnProduct {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {m : ℝ} (hm : 0 < m) (U : ScreeningPotentialSection Ω) (q : Fin n → ScreeningRadius) :=
  (physicalScreeningOnProduct m hm U q).reindex validScreeningSample measurable_validScreeningSample

theorem physicalScreeningValidOnProduct_operator {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {m : ℝ} (hm : 0 < m) (U : ScreeningPotentialSection Ω) (q : Fin n → ScreeningRadius) (ω) :
    (physicalScreeningValidOnProduct hm U q).operator ω =
      (physicalScreeningOnProduct m hm U q).operator (validScreeningSample ω) :=
  ScreeningPotentialSection.operator_reindex _ _ _ _

theorem physicalHeatCumulant_congr_ae {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (P : Measure Ω) {t : ℝ} (ht : 0 < t) (V V' : I → Ω → UnitTorusOperator)
    (hV : ∀ i, V i =ᵐ[P] V' i) : physicalHeatCumulant P ht V = physicalHeatCumulant P ht V' := by
  funext x
  apply uvOrderedCumulant_congr_ae
  exact fun i ↦ (hV i).mono fun _ h ↦ congrArg (fun v ↦ physicalHeatSmoothedKernel ht v (x (i,false),x (i,true))) h

theorem physicalHeatCumulant_comp_validScreeningSample {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (P : Measure Ω) [IsProbabilityMeasure P] (L : ℝ) {n : ℕ} (q : Fin n → ScreeningRadius)
    {t : ℝ} (ht : 0 < t) (V : I → (Ω × (Fin n → UnitTorusCandidate)) → UnitTorusOperator) :
    physicalHeatCumulant (physicalScreeningProductLaw P L q) ht (fun i ↦ V i ∘ validScreeningSample) =
      physicalHeatCumulant (physicalScreeningProductLaw P L q) ht V :=
  physicalHeatCumulant_congr_ae _ ht _ _ fun i ↦
    (ae_validScreeningSample_eq P L q).mono fun _ h ↦ congrArg (V i) h

theorem ordinaryEffectivePath_physicalScreeningValidOnProduct {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {m r₀ : ℝ} (hm : 0 < m) (U : ScreeningPotentialSection Ω) (q : Fin n → ScreeningRadius) (s : ℝ) :
    ordinaryEffectivePath hm r₀ (physicalScreeningValidOnProduct hm U q).operator s =
      ordinaryEffectivePath hm r₀ (physicalScreeningOnProduct m hm U q).operator s ∘ validScreeningSample := by
  funext ω
  unfold ordinaryEffectivePath
  rw [physicalScreeningValidOnProduct_operator]
  rfl

theorem physicalHeatCumulant_validGeneratorSlots {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (P : Measure Ω) [IsProbabilityMeasure P] (L : ℝ) {n : ℕ} (q : Fin n → ScreeningRadius)
    {t : ℝ} (ht : 0 < t) (V : (Ω × (Fin n → UnitTorusCandidate)) → UnitTorusOperator)
    (H : UnitTorusOperator) (i : I) :
    physicalHeatCumulant (physicalScreeningProductLaw P L q) ht
      (ordinaryGeneratorSlots (V ∘ validScreeningSample) H i) =
    physicalHeatCumulant (physicalScreeningProductLaw P L q) ht (ordinaryGeneratorSlots V H i) := by
  have h : ordinaryGeneratorSlots (V ∘ validScreeningSample) H i =
      fun j ↦ ordinaryGeneratorSlots V H i j ∘ validScreeningSample := by
    funext j ω
    unfold ordinaryGeneratorSlots
    by_cases hj : j = i
    · subst j
      simp only [Function.update_self,Function.comp_apply]
    · simp only [Function.update_of_ne hj,Function.comp_apply]
  rw [h]
  exact physicalHeatCumulant_comp_validScreeningSample P L q ht _

theorem physicalFrozenCumulantGenerator_validOnProduct {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (P : Measure Ω) [IsProbabilityMeasure P] (L : ℝ) {n : ℕ} (q : Fin n → ScreeningRadius)
    {m r₀ t : ℝ} (hm : 0 < m) (hr₀ : 0 < r₀) (ht : 0 < t) (U : ScreeningPotentialSection Ω)
    (x : I × Bool → UnitTorus) (s : ℝ) :
    physicalFrozenCumulantGenerator (physicalScreeningProductLaw P L q) hm hr₀ ht
      (physicalScreeningValidOnProduct hm U q).operator x s =
    physicalFrozenCumulantGenerator (physicalScreeningProductLaw P L q) hm hr₀ ht
      (physicalScreeningOnProduct m hm U q).operator x s := by
  rw [physicalFrozenCumulantGenerator_eq_sum_generatorSlots,physicalFrozenCumulantGenerator_eq_sum_generatorSlots]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ordinaryEffectivePath_physicalScreeningValidOnProduct]
  exact congrFun (physicalHeatCumulant_validGeneratorSlots P L q ht _ _ i) x

theorem physicalHeatCumulant_validEffectivePath {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (P : Measure Ω) [IsProbabilityMeasure P] (L : ℝ) {n : ℕ} (q : Fin n → ScreeningRadius)
    {m r₀ t : ℝ} (hm : 0 < m) (ht : 0 < t) (U : ScreeningPotentialSection Ω) (s : ℝ) :
    physicalHeatCumulant (physicalScreeningProductLaw P L q) ht
      (fun _ : I ↦ ordinaryEffectivePath hm r₀ (physicalScreeningValidOnProduct hm U q).operator s) =
    physicalHeatCumulant (physicalScreeningProductLaw P L q) ht
      (fun _ : I ↦ ordinaryEffectivePath hm r₀ (physicalScreeningOnProduct m hm U q).operator s) := by
  rw [ordinaryEffectivePath_physicalScreeningValidOnProduct]
  exact physicalHeatCumulant_comp_validScreeningSample P L q ht _

set_option maxHeartbeats 1300000 in
theorem physicalFrozenCumulantGenerator_valid_reflect {Ω I : Type*}
    [MeasurableSpace Ω] [Fintype I] {P : Measure Ω} [IsProbabilityMeasure P]
    {m r₀ t s d D ε B : ℝ} (hm : 0 < m) (hr : 0 < r₀) (ht : 0 < t)
    (hd : 0 < d) (hD : 0 ≤ D) (hε : 0 < ε) (hB : 0 ≤ B)
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (strength C L : ℝ) {n : ℕ} (q : Fin n → ScreeningRadius) (x : I × Bool → UnitTorus) :
    let μ := physicalScreeningProductLaw P L q
    let U₀ := clampedScreeningInitial hB strength ε C (φ.sample W ε) (φ.measurable_sample W ε)
    let U := physicalScreeningValidOnProduct hm U₀ q
    (∀ u ∈ Metric.ball s d, ∀ ω, IsUnit (1 - U.operator ω * cutoffGreenLog m hm r₀ u)) →
    (∀ u ∈ Metric.ball s d, ∀ ω, ‖ordinaryEffectivePath hm r₀ U.operator u ω‖ ≤ D) →
    (∀ u ∈ Metric.ball s d, ‖cutoffHeatLog m hr u‖ ≤ D) →
    physicalFrozenCumulantGenerator μ hm hr ht U.operator (Neg.neg ∘ x) s =
      physicalFrozenCumulantGenerator μ hm hr ht U.operator x s := by
  intro μ U₀ U hUnit hBound hHeat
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
    dsimp only [F,U,μ]
    rw [physicalHeatCumulant_validEffectivePath (I := I) P L q (r₀ := r₀) hm ht U₀ u]
    unfold ordinaryEffectivePath
    rw [hK]
    exact physicalEffectiveCumulant_reflect ht φ W m (cutoffTime r₀ u) hm hτ hB hε strength C L q
      (fun _ : I ↦ false) x
  have h' := (hDeriv (Neg.neg ∘ x)).congr_of_eventuallyEq (.of_forall fun u ↦ (hEq u).symm)
  exact h'.unique (hDeriv x)

end FixedMass
