import FixedMass.PhysicalMarkedPairSplit
import FixedMass.PhysicalMeanGeneratorSpatial

/-! The marked one-slot spatial generator splits into its two mixed
covariances and the two products of one-slot means. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private def emptyDoubleRootIndex (I : Type*) : Option (Option {i : I // i ∈ (∅ : Finset I)}) ≃ Fin 2 where
  toFun j := j.elim 0 (fun _ => 1)
  invFun j := if j = 0 then none else some none
  left_inv j := by
    rcases j with _ | (_ | j)
    · rfl
    · rfl
    · exact (Finset.not_mem_empty _ j.property).elim
  right_inv j := by fin_cases j <;> rfl

theorem twoRootOrderedCumulant_empty_eq_pair {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (P : Measure Ω) (X : I → Ω → ℂ) (L R : Ω → ℂ) :
    twoRootOrderedCumulant P X L R ∅ = uvOrderedCumulant P (![L,R] : Fin 2 → Ω → ℂ) := by
  let e := emptyDoubleRootIndex I
  have h : (fun j : Option (Option {i : I // i ∈ (∅ : Finset I)}) => j.elim L (fun k => k.elim R (fun i => X i.1))) =
      (![L,R] : Fin 2 → Ω → ℂ) ∘ e := by
    funext j
    rcases j with _ | (_ | j)
    · rfl
    · rfl
    · exact (Finset.not_mem_empty _ j.property).elim
  unfold twoRootOrderedCumulant
  rw [h,uvOrderedCumulant_reindex]

theorem orderedCumulantSplitSource_fin_one {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Fin 1 → Ω → ℂ) (L R : Ω → ℂ) (i : Fin 1) :
    orderedCumulantSplitSource P X i L R = uvOrderedCumulant P (![L,R] : Fin 2 → Ω → ℂ)+
      (∫ ω,L ω ∂P)*(∫ ω,R ω ∂P) := by
  have hRem : hierarchyRemaining i = (∅ : Finset (Fin 1)) := by ext j; simp [hierarchyRemaining,Subsingleton.elim j i]
  unfold orderedCumulantSplitSource
  rw [hRem,twoRootOrderedCumulant_empty_eq_pair]
  simp only [Finset.powerset_empty,Finset.sum_singleton,Finset.sdiff_empty,oneRootOrderedCumulant_empty_eq_mean]

set_option maxHeartbeats 1500000 in
theorem physicalMarkedMeanHeatKernel_hasDerivAt_two_splits {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {m r₀ α s δ M D : ℝ} (hm : 0 < m) (hr : 0 < r₀) (hα : 0 < α) (hα' : α < 1 / 2)
    (hδ : 0 < δ) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (U : Ω → UnitTorusOperator) (hU : ∀ ω, ‖U ω‖ ≤ M)
    (hApply : ∀ u, Measurable (fun ω => U ω u))
    (hUnit : ∀ v ∈ Metric.ball s δ, ∀ ω, IsUnit (1-U ω*cutoffGreenLog m hm r₀ v))
    (hV : ∀ v ∈ Metric.ball s δ, ∀ ω, ‖ordinaryEffectivePath hm r₀ U v ω‖ ≤ D)
    (hJ : ∀ v ∈ Metric.ball s δ, ∀ ω, ‖effectiveMarked (cutoffGreenLog m hm r₀ v) (U ω)‖ ≤ D)
    (hH : ∀ v ∈ Metric.ball s δ, ‖cutoffHeatLog m hr v‖ ≤ D)
    (y : Fin 1 → UnitTorus) :
    let τ := cutoffTime r₀ s
    let ht := mul_pos hα (cutoffTime_pos hr s)
    let K := physicalResidualConnector m α τ
    let V := ordinaryEffectivePath hm r₀ U s
    let J (v : ℝ) (ω : Ω) := effectiveMarked (cutoffGreenLog m hm r₀ v) (U ω)
    let L (A : Ω → UnitTorusOperator) (z : UnitTorus × UnitTorus) (ω : Ω) :=
      K (z.1-z.2)*physicalHeatSmoothedKernel ht (A ω) (0,z.1)
    let R (A : Ω → UnitTorusOperator) (z : UnitTorus × UnitTorus) (ω : Ω) :=
      physicalHeatSmoothedKernel ht (A ω) (z.2,y 0)
    let C₂ (A B : Ω → UnitTorusOperator) (z : UnitTorus × UnitTorus) :=
      uvOrderedCumulant P (![L A z,R B z] : Fin 2 → Ω → ℂ)
    let M₂ (A B : Ω → UnitTorusOperator) (z : UnitTorus × UnitTorus) := (∫ ω,L A z ω ∂P)*(∫ ω,R B z ω ∂P)
    HasDerivAt (fun v => physicalRelativeCumulant P ht (fun _ : Fin 1 => J v) physicalMeanEndpointOrder y)
      ((∫ z,C₂ (J s) V z+M₂ (J s) V z)+(∫ z,C₂ V (J s) z+M₂ V (J s) z)) s := by
  intro τ ht K V J L R C₂ M₂
  let x (i : Fin 1 × Bool) := if i.2 then y 0 else 0
  have h := physicalMarkedHeatCumulant_hasDerivAt_split_residual P hm hr hα hα' hδ hM hD U hU hApply
    hUnit hV hJ hH (0 : Fin 1) x
  dsimp only at h
  simp only [Fin.sum_univ_one,if_pos rfl,orderedCumulantSplitSource_fin_one,x,Bool.false_eq_true,if_false,if_true] at h
  convert h using 1
  funext v
  unfold physicalRelativeCumulant
  congr 1
  · funext i p
    fin_cases i
    simp only [physicalMarkedEffectiveSlots,J]
    split
    · rfl
    · rename_i h
      exact (h (Subsingleton.elim _ _)).elim
  · funext i
    rcases i with ⟨i,b⟩
    fin_cases i
    cases b <;> rfl

end FixedMass
