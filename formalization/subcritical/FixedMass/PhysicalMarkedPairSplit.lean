import FixedMass.PhysicalMarkedSplitGenerator
import PAM4D.TaggedRootedCovariance

/-! A mixed pair has exactly two singleton attachments from splitting
its marked slot. All other binary terms retain an ordinary mean. -/

open Function MeasureTheory PAM4D
open scoped BigOperators Classical FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private def emptyRootIndex (I : Type*) : Option {i : I // i ∈ (∅ : Finset I)} ≃ Fin 1 where
  toFun _ := 0
  invFun _ := none
  left_inv i := by cases i with
    | none => rfl
    | some j => exact (Finset.not_mem_empty _ j.property).elim
  right_inv i := by fin_cases i; rfl

private def singletonRootIndex {I : Type*} (i : I) : Option {j : I // j ∈ ({i} : Finset I)} ≃ Fin 2 where
  toFun j := j.elim 0 (fun _ => 1)
  invFun j := if j = 0 then none else some ⟨i,Finset.mem_singleton_self _⟩
  left_inv j := by
    cases j with
    | none => rfl
    | some j =>
      simp only [Option.elim_some,show (1:Fin 2) ≠ 0 by decide,if_false,Option.some.injEq]
      exact Subtype.ext (Finset.mem_singleton.mp j.property).symm
  right_inv j := by fin_cases j <;> rfl

private def singletonDoubleRootIndex {I : Type*} (i : I) :
    Option (Option {j : I // j ∈ ({i} : Finset I)}) ≃ Fin 3 where
  toFun j := j.elim 0 (fun a => a.elim 1 (fun _ => 2))
  invFun j := if j = 0 then none else if j = 1 then some none else some (some ⟨i,Finset.mem_singleton_self _⟩)
  left_inv j := by
    rcases j with _ | (_ | j)
    · rfl
    · rfl
    · simp only [Option.elim_some,show (2:Fin 3) ≠ 0 by decide,show (2:Fin 3) ≠ 1 by decide,if_false,Option.some.injEq]
      exact Subtype.ext (Finset.mem_singleton.mp j.property).symm
  right_inv j := by fin_cases j <;> rfl

theorem oneRootOrderedCumulant_empty_eq_mean {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (P : Measure Ω) (X : I → Ω → ℂ) (L : Ω → ℂ) : oneRootOrderedCumulant P X L ∅ = ∫ ω,L ω ∂P := by
  let e := emptyRootIndex I
  have h : (fun j : Option {i : I // i ∈ (∅ : Finset I)} => j.elim L (fun i => X i.1)) =
      (fun _ : Fin 1 => L) ∘ e := by
    funext j
    cases j with
    | none => rfl
    | some i => exact (Finset.not_mem_empty _ i.property).elim
  unfold oneRootOrderedCumulant
  rw [h,uvOrderedCumulant_reindex,uvOrderedCumulant_fin_one]

theorem oneRootOrderedCumulant_singleton_eq_pair {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (P : Measure Ω) (X : I → Ω → ℂ) (L : Ω → ℂ) (i : I) :
    oneRootOrderedCumulant P X L {i} = uvOrderedCumulant P (![L,X i] : Fin 2 → Ω → ℂ) := by
  let e := singletonRootIndex i
  have h : (fun j : Option {j : I // j ∈ ({i} : Finset I)} => j.elim L (fun j => X j.1)) =
      (![L,X i] : Fin 2 → Ω → ℂ) ∘ e := by
    funext j
    cases j with
    | none => rfl
    | some j => change X j.1 = X i; rw [Finset.mem_singleton.mp j.property]
  unfold oneRootOrderedCumulant
  rw [h,uvOrderedCumulant_reindex]

theorem twoRootOrderedCumulant_singleton_eq_triple {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (P : Measure Ω) (X : I → Ω → ℂ) (L R : Ω → ℂ) (i : I) :
    twoRootOrderedCumulant P X L R {i} = uvOrderedCumulant P (![L,R,X i] : Fin 3 → Ω → ℂ) := by
  let e := singletonDoubleRootIndex i
  have h : (fun j : Option (Option {j : I // j ∈ ({i} : Finset I)}) => j.elim L (fun k => k.elim R (fun j => X j.1))) =
      (![L,R,X i] : Fin 3 → Ω → ℂ) ∘ e := by
    funext j
    rcases j with _ | (_ | j)
    · rfl
    · rfl
    · change X j.1 = X i; rw [Finset.mem_singleton.mp j.property]
  unfold twoRootOrderedCumulant
  rw [h,uvOrderedCumulant_reindex]

theorem orderedCumulantSplitSource_fin_two {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Fin 2 → Ω → ℂ) (L R : Ω → ℂ) (i : Fin 2) :
    let j := 1-i
    orderedCumulantSplitSource P X i L R =
      uvOrderedCumulant P (![L,R,X j] : Fin 3 → Ω → ℂ)+
      (∫ ω,L ω ∂P)*uvOrderedCumulant P (![R,X j] : Fin 2 → Ω → ℂ)+
      uvOrderedCumulant P (![L,X j] : Fin 2 → Ω → ℂ)*(∫ ω,R ω ∂P) := by
  intro j
  have hRem : hierarchyRemaining i = ({j} : Finset (Fin 2)) := by
    ext k
    fin_cases i <;> fin_cases k <;> simp [j,hierarchyRemaining]
  have hPow : ({j} : Finset (Fin 2)).powerset = {∅,{j}} := by
    change (insert j ∅ : Finset (Fin 2)).powerset = _
    rw [Finset.powerset_insert]
    simp [Finset.powerset_empty]
    ext S
    simp
  have hNe : (∅ : Finset (Fin 2)) ≠ {j} := by
    intro h
    have hMem : j ∈ ({j} : Finset (Fin 2)) := Finset.mem_singleton_self _
    rw [← h] at hMem
    exact Finset.not_mem_empty _ hMem
  unfold orderedCumulantSplitSource
  rw [hRem,twoRootOrderedCumulant_singleton_eq_triple]
  rw [hPow,Finset.sum_insert (by simpa only [Finset.mem_singleton] using hNe),Finset.sum_singleton]
  simp only [Finset.sdiff_empty,Finset.sdiff_self,oneRootOrderedCumulant_empty_eq_mean,oneRootOrderedCumulant_singleton_eq_pair]
  ring

set_option maxHeartbeats 1300000 in
theorem physicalMixedPairHeatCumulant_hasDerivAt_three_splits {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {m r₀ α s δ M D : ℝ} (hm : 0 < m) (hr : 0 < r₀) (hα : 0 < α) (hα' : α < 1/2)
    (hδ : 0 < δ) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (U : Ω → UnitTorusOperator) (hU : ∀ ω, ‖U ω‖ ≤ M)
    (hApply : ∀ u, Measurable (fun ω => U ω u))
    (hUnit : ∀ v ∈ Metric.ball s δ, ∀ ω, IsUnit (1-U ω*cutoffGreenLog m hm r₀ v))
    (hV : ∀ v ∈ Metric.ball s δ, ∀ ω, ‖ordinaryEffectivePath hm r₀ U v ω‖ ≤ D)
    (hJ : ∀ v ∈ Metric.ball s δ, ∀ ω, ‖effectiveMarked (cutoffGreenLog m hm r₀ v) (U ω)‖ ≤ D)
    (hH : ∀ v ∈ Metric.ball s δ, ‖cutoffHeatLog m hr v‖ ≤ D)
    (x : Fin 2 × Bool → UnitTorus) :
    let τ := cutoffTime r₀ s
    let ht := mul_pos hα (cutoffTime_pos hr s)
    let K := physicalResidualConnector m α τ
    let V := ordinaryEffectivePath hm r₀ U s
    let J (ω : Ω) := effectiveMarked (cutoffGreenLog m hm r₀ s) (U ω)
    let X (i : Fin 2) (ω : Ω) := physicalHeatSmoothedKernel ht
      (physicalMarkedEffectiveSlots 0 hm r₀ U s i ω) (x (i,false),x (i,true))
    let L (i : Fin 2) (A : Ω → UnitTorusOperator) (z : UnitTorus × UnitTorus) (ω : Ω) :=
      K (z.1-z.2)*physicalHeatSmoothedKernel ht (A ω) (x (i,false),z.1)
    let R (i : Fin 2) (B : Ω → UnitTorusOperator) (z : UnitTorus × UnitTorus) (ω : Ω) :=
      physicalHeatSmoothedKernel ht (B ω) (z.2,x (i,true))
    let C₃ (i : Fin 2) (A B : Ω → UnitTorusOperator) (z : UnitTorus × UnitTorus) :=
      uvOrderedCumulant P (![L i A z,R i B z,X (1-i)] : Fin 3 → Ω → ℂ)
    let ML (i : Fin 2) (A B : Ω → UnitTorusOperator) (z : UnitTorus × UnitTorus) :=
      (∫ ω,L i A z ω ∂P)*uvOrderedCumulant P (![R i B z,X (1-i)] : Fin 2 → Ω → ℂ)
    let MR (i : Fin 2) (A B : Ω → UnitTorusOperator) (z : UnitTorus × UnitTorus) :=
      uvOrderedCumulant P (![L i A z,X (1-i)] : Fin 2 → Ω → ℂ)*(∫ ω,R i B z ω ∂P)
    HasDerivAt (fun v => physicalHeatCumulant P ht (physicalMarkedEffectiveSlots 0 hm r₀ U v) x)
      ((∫ z,C₃ 0 J V z+ML 0 J V z+MR 0 J V z)+
        (∫ z,C₃ 0 V J z+ML 0 V J z+MR 0 V J z)+
        (∫ z,C₃ 1 V V z+ML 1 V V z+MR 1 V V z)) s := by
  intro τ ht K V J X L R C₃ ML MR
  have h := physicalMarkedHeatCumulant_hasDerivAt_split_residual P hm hr hα hα' hδ hM hD U hU hApply
    hUnit hV hJ hH 0 x
  dsimp only at h
  simp only [Fin.sum_univ_two,if_pos rfl,if_neg (by decide : (1:Fin 2) ≠ 0)] at h
  simp_rw [orderedCumulantSplitSource_fin_two] at h
  exact h

end FixedMass
