import FixedMass.PhysicalMarkedGeneratorMeasurable
import FixedMass.PhysicalMarkedMixedDefect

/-! Joint measurability of each frozen mixed insertion on the closed
physical interval, at the common observation heat time. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance (priority := 2000) markedMixedRegularFinDecEq : DecidableEq (Fin 2) := Classical.decEq _

set_option maxHeartbeats 850000 in
theorem measurable_physicalHeatCumulant_parameter_slots {Ω I S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S] [Fintype I] (P : Measure Ω) [SFinite P]
    {t : ℝ} (ht : 0 < t) (A : I → S → Ω → UnitTorusOperator)
    (hA : ∀ i f, Measurable (fun z : S × Ω => A i z.1 z.2 f)) :
    Measurable (fun z : S × (I × Bool → UnitTorus) =>
      physicalHeatCumulant P ht (fun i => A i z.1) z.2) := by
  let Z := S × (I × Bool → UnitTorus)
  let F (i : I) (z : Z) (ω : Ω) :=
    physicalHeatSmoothedKernel ht (A i z.1 ω) (z.2 (i,false),z.2 (i,true))
  have hF (i : I) : Measurable (uncurry (F i)) := by
    let B (z : Z × Ω) : (UnitTorus × UnitTorus) × (S × Ω) :=
      ((z.1.2 (i,false),z.1.2 (i,true)),(z.1.1,z.2))
    have hX (k : Bool) : Measurable (fun z : Z × Ω => z.1.2 (i,k)) :=
      (measurable_pi_apply (i,k)).comp (measurable_snd.comp measurable_fst)
    have hB : Measurable B := (hX false).prodMk (hX true) |>.prodMk
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    change Measurable ((fun p : (UnitTorus × UnitTorus) × (S × Ω) =>
      physicalHeatSmoothedKernel ht (A i p.2.1 p.2.2) p.1) ∘ B)
    exact (measurable_physicalHeatKernelField ht (fun z : S × Ω => A i z.1 z.2) (hA i)).comp hB
  change Measurable (fun z : Z => uvOrderedCumulant P (fun i ω => F i z ω))
  exact measurable_orderedCumulant_parameter P F hF

def physicalMarkedMixedClockInsertion {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {m r₀ t : ℝ} (hm : 0 < m) (hr : 0 < r₀) (ht : 0 < t)
    (U : Ω → UnitTorusOperator) (left right : Bool) (i : Fin 2) (s : ℝ) :
    (Fin 3 → UnitTorus) → ℂ :=
  let V := ordinaryEffectivePath hm r₀ U s
  let J (ω : Ω) := effectiveMarked (cutoffGreenLog m hm r₀ s) (U ω)
  let M (mark : Bool) := if mark then J else V
  physicalMarkedMixedInsertion P ht V J (M left) (M right) (cutoffHeatLog m hr s) i

set_option maxHeartbeats 1600000 in
theorem measurable_physicalMarkedMixedClockInsertion {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [SFinite P] {m r₀ t a b M : ℝ} (hm : 0 < m) (hr : 0 < r₀) (ht : 0 < t) (hM : 0 ≤ M)
    (U : Ω → UnitTorusOperator) (hU : ∀ ω, ‖U ω‖ ≤ M) (hApply : ∀ f, Measurable (fun ω => U ω f))
    (hUnit : ∀ s ∈ Icc a b, ∀ ω, IsUnit (1-U ω*cutoffGreenLog m hm r₀ s))
    (left right : Bool) (i : Fin 2) :
    Measurable (fun q : Icc a b × (Fin 3 → UnitTorus) =>
      physicalMarkedMixedClockInsertion P hm hr ht U left right i q.1.1 q.2) := by
  letI : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
  let S := Icc a b
  let Z := Fin 3 → UnitTorus
  let V (s : S) := ordinaryEffectivePath hm r₀ U s.1
  let J (s : S) (ω : Ω) := effectiveMarked (cutoffGreenLog m hm r₀ s.1) (U ω)
  let K (b : Bool) (s : S) := if b then J s else V s
  let H (q : S × Ω) := cutoffHeatLog m hr q.1.1
  let A (s : S) : Fin 2 → Ω → UnitTorusOperator := Function.update (![J s,V s] : Fin 2 → _) i
    (fun ω => K left s ω*cutoffHeatLog m hr s.1*K right s ω)
  have hV (f : UnitTorusL2) : Measurable (fun q : S × Ω => V q.1 q.2 f) :=
    measurable_ordinaryEffectivePath_apply_closedInterval hm hr hM U hU hApply hUnit f
  have hJ (f : UnitTorusL2) : Measurable (fun q : S × Ω => J q.1 q.2 f) :=
    measurable_effectiveMarkedPath_apply_closedInterval hm hr hM U hU hApply hUnit f
  have hK (b : Bool) (f : UnitTorusL2) : Measurable (fun q : S × Ω => K b q.1 q.2 f) := by
    cases b
    · exact hV f
    · exact hJ f
  have hH : Measurable H := by
    have hEq : H = deriv (cutoffGreenLog m hm r₀) ∘ (fun q : S × Ω => q.1.1) :=
      funext fun q => (hasDerivAt_cutoffGreenLog hm hr q.1.1).deriv.symm
    rw [hEq]
    exact (measurable_deriv _).comp (measurable_subtype_coe.comp measurable_fst)
  have hHa (f : UnitTorusL2) : Measurable (fun q => H q f) :=
    (ContinuousLinearMap.apply ℂ UnitTorusL2 f).measurable.comp hH
  have hA (j : Fin 2) (f : UnitTorusL2) : Measurable (fun q : S × Ω => A q.1 j q.2 f) := by
    by_cases hj : j=i
    · subst j
      simp only [A,Function.update_self,ContinuousLinearMap.mul_apply]
      exact measurable_operator_apply_random (fun q : S × Ω => K left q.1 q.2) (hK left)
        (measurable_operator_apply_random H hHa (hK right f))
    · simp only [A,Function.update_of_ne hj]
      fin_cases j
      · exact hJ f
      · exact hV f
  let e (z : Z) := Fin.cons (α := fun _ => UnitTorus) 0 z ∘ coarseCovarianceOrder
  have he : Measurable e := measurable_pi_lambda _ fun j => by
    change Measurable (fun z : Z => Fin.cons (α := fun _ => UnitTorus) 0 z (coarseCovarianceOrder j))
    cases coarseCovarianceOrder j using Fin.cases with
    | zero => simp only [Fin.cons_zero]; exact measurable_const
    | succ k => simp only [Fin.cons_succ]; exact measurable_pi_apply k
  change Measurable ((fun p : S × (Fin 2 × Bool → UnitTorus) =>
    physicalHeatCumulant P ht (A p.1) p.2) ∘ (fun q : S × Z => (q.1,e q.2)))
  exact (measurable_physicalHeatCumulant_parameter_slots P ht (fun j s => A s j) hA).comp
    (measurable_fst.prodMk (he.comp measurable_snd))

theorem measurable_physicalMarkedMixedSourceAtHeat_closedInterval {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [SFinite P] {m r₀ t a b M : ℝ} (hm : 0 < m) (hr : 0 < r₀) (ht : 0 < t) (hM : 0 ≤ M)
    (U : Ω → UnitTorusOperator) (hU : ∀ ω, ‖U ω‖ ≤ M) (hApply : ∀ f, Measurable (fun ω => U ω f))
    (hUnit : ∀ s ∈ Icc a b, ∀ ω, IsUnit (1-U ω*cutoffGreenLog m hm r₀ s)) :
    Measurable (fun q : Icc a b × (Fin 3 → UnitTorus) =>
      physicalMarkedMixedSourceAtHeat P ht (ordinaryEffectivePath hm r₀ U q.1.1)
        (fun ω => effectiveMarked (cutoffGreenLog m hm r₀ q.1.1) (U ω)) (cutoffHeatLog m hr q.1.1) q.2) := by
  have h := measurable_physicalMarkedMixedClockInsertion P hm hr ht hM U hU hApply hUnit
  exact ((h true false 0).add (h false true 0)).add (h false false 1)

end FixedMass
