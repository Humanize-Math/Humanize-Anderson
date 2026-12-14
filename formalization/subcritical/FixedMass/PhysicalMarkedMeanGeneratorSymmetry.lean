import FixedMass.PhysicalMarkedMeanGenerator
import FixedMass.PhysicalCumulantValidMarks

/-! Symmetry of the actual frozen marked generator follows by
differentiating the invariant marked mean. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2300000 in
theorem physicalMarkedMeanGenerator_valid_translate_reflect {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {m r₀ t s d D B ε : ℝ} (hm : 0 < m) (hr : 0 < r₀) (ht : 0 < t)
    (hd : 0 < d) (hD : 0 ≤ D) (hB : 0 ≤ B) (hε : 0 < ε) (strength C L : ℝ)
    {n : ℕ} (q : Fin n → ScreeningRadius) :
    let μ := physicalScreeningProductLaw P L q
    let U₀ := clampedScreeningInitial hB strength ε C (φ.sample W ε) (φ.measurable_sample W ε)
    let U := physicalScreeningValidOnProduct hm U₀ q
    (∀ v ∈ Metric.ball s d, ∀ ω, IsUnit (1-U.operator ω*cutoffGreenLog m hm r₀ v)) →
    (∀ v ∈ Metric.ball s d, ∀ ω, ‖ordinaryEffectivePath hm r₀ U.operator v ω‖ ≤ D) →
    (∀ v ∈ Metric.ball s d, ∀ ω, ‖effectiveMarked (cutoffGreenLog m hm r₀ v) (U.operator ω)‖ ≤ D) →
    (∀ v ∈ Metric.ball s d, ‖cutoffHeatLog m hr v‖ ≤ D) →
    let V := ordinaryEffectivePath hm r₀ U.operator s
    let J (ω : Ω × (Fin n → UnitTorusCandidate)) := effectiveMarked (cutoffGreenLog m hm r₀ s) (U.operator ω)
    let G (_ : Fin 1) := physicalMarkedOneGenerator V J (cutoffHeatLog m hr s)
    (∀ a x, physicalHeatCumulant μ ht G ((a+·) ∘ x) = physicalHeatCumulant μ ht G x) ∧
    (∀ z, physicalRelativeCumulant μ ht G physicalMeanEndpointOrder (-z) =
      physicalRelativeCumulant μ ht G physicalMeanEndpointOrder z) := by
  intro μ U₀ U hUnit hV hJ hH V J G
  letI : IsProbabilityMeasure μ := physicalScreeningProductLaw_isProbabilityMeasure P L q
  let E (v : ℝ) (x : Fin 1 × Bool → UnitTorus) := physicalHeatCumulant μ ht
    (fun _ : Fin 1 => fun ω => effectiveMarked (cutoffGreenLog m hm r₀ v) (U.operator ω)) x
  have hDeriv (x : Fin 1 × Bool → UnitTorus) : HasDerivAt (fun v => E v x) (physicalHeatCumulant μ ht G x) s := by
    have h := physicalMarkedHeatCumulant_hasDerivAt μ hm hr ht hd U.bound_nonneg hD U.operator
      U.operator_norm_le U.operator_measurable hUnit hV hJ hH (0 : Fin 1) x
    have hEff (v : ℝ) : physicalMarkedEffectiveSlots (0 : Fin 1) hm r₀ U.operator v =
        fun (_ : Fin 1) ω => effectiveMarked (cutoffGreenLog m hm r₀ v) (U.operator ω) := by
      funext i ω
      rw [physicalMarkedEffectiveSlots,if_pos (Subsingleton.elim i 0)]
    have hGen : physicalMarkedGeneratorSlots (0 : Fin 1) hm hr U.operator s 0 = G := by
      funext i ω
      rw [Subsingleton.elim i (0:Fin 1)]
      simp only [physicalMarkedGeneratorSlots,Function.update_self,if_true,if_pos rfl,G,V,J,physicalMarkedOneGenerator]
    simpa only [E,Fin.sum_univ_one,hEff,hGen] using h
  have hRaw (v : ℝ) (x : Fin 1 × Bool → UnitTorus) : E v x =
      physicalEffectiveCumulant (P := μ) ht m (cutoffTime r₀ v) hm (cutoffTime_pos hr v) (physicalScreeningOnProduct m hm U₀ q)
        (fun _ : Fin 1 => true) x := by
    let J₀ (ω : Ω × (Fin n → UnitTorusCandidate)) := effectiveMarked
      (cutoffGreen m (cutoffTime r₀ v) hm (cutoffTime_pos hr v)) ((physicalScreeningOnProduct m hm U₀ q).operator ω)
    have hEq : (fun ω => effectiveMarked (cutoffGreenLog m hm r₀ v) (U.operator ω)) = J₀ ∘ validScreeningSample := by
      funext ω
      rw [physicalScreeningValidOnProduct_operator,cutoffGreenLog,cutoffGreenPath_of_pos hm (cutoffTime_pos hr v)]
      rfl
    have hSlots : (fun (_ : Fin 1) ω => effectiveMarked (cutoffGreenLog m hm r₀ v) (U.operator ω)) =
        fun (_ : Fin 1) => J₀ ∘ validScreeningSample := by
      funext i
      exact hEq
    simp only [E,hSlots,physicalEffectiveCumulant,if_true]
    exact congrFun (physicalHeatCumulant_comp_validScreeningSample P L q ht (fun _ : Fin 1 => J₀)) x
  have hESta (v : ℝ) (a : UnitTorus) (x : Fin 1 × Bool → UnitTorus) : E v ((a+·) ∘ x) = E v x := by
    rw [hRaw,hRaw]
    exact physicalEffectiveCumulant_translate ht φ W m (cutoffTime r₀ v) hm (cutoffTime_pos hr v) hB hε strength C L q
      (fun _ : Fin 1 => true) x a
  have hERef (v : ℝ) (x : Fin 1 × Bool → UnitTorus) : E v (Neg.neg ∘ x) = E v x := by
    rw [hRaw,hRaw]
    exact physicalEffectiveCumulant_reflect ht φ W m (cutoffTime r₀ v) hm (cutoffTime_pos hr v) hB hε strength C L q
      (fun _ : Fin 1 => true) x
  constructor
  · intro a x
    exact ((hDeriv ((a+·) ∘ x)).congr_of_eventuallyEq (.of_forall fun v => (hESta v a x).symm)).unique (hDeriv x)
  · intro z
    let e := physicalMeanEndpointOrder
    have hArg : Fin.cons (α := fun _ => UnitTorus) 0 (-z) ∘ e = Neg.neg ∘ (Fin.cons 0 z ∘ e) := by
      funext i
      simp only [Function.comp_apply]
      cases e i using Fin.cases <;> simp only [Fin.cons_zero,Fin.cons_succ,Pi.neg_apply,neg_zero]
    unfold physicalRelativeCumulant
    change physicalHeatCumulant μ ht G (Fin.cons 0 (-z) ∘ e) = _
    rw [hArg]
    exact ((hDeriv (Neg.neg ∘ (Fin.cons 0 z ∘ e))).congr_of_eventuallyEq
      (.of_forall fun v => (hERef v (Fin.cons 0 z ∘ e)).symm)).unique (hDeriv (Fin.cons 0 z ∘ e))

end FixedMass
