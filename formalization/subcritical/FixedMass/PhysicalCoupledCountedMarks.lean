import FixedMass.PhysicalCoupledRawMarkProjection
import FixedMass.PoissonScheduleConditioning

/-! Within the physical count fibres, translate the two independent
arrays of marks into the coupled mark table used by the local contour. -/

open Function MeasureTheory PAM4D ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace FixedMass
noncomputable section

def physicalCountedPoissonCentres : {n : ℕ} → (k₀ k₁ : Fin n → ℕ) →
    (Fin n → ScreeningRadius) → (∀ i, Fin (k₀ i) → UnitTorus) → (∀ i, Fin (k₁ i) → UnitTorus) →
    List (ScreeningRadius × CandidateConfiguration UnitTorus × CandidateConfiguration UnitTorus)
  | 0,_,_,_,_,_ => []
  | _+1,k₀,k₁,q,c₀,c₁ =>
      (q 0,candidateMk (k₀ 0) (c₀ 0),candidateMk (k₁ 0) (c₁ 0)) ::
        physicalCountedPoissonCentres (k₀ ∘ Fin.succ) (k₁ ∘ Fin.succ) (q ∘ Fin.succ)
          (fun i ↦ c₀ i.succ) (fun i ↦ c₁ i.succ)

theorem physicalCountedPoissonCentres_eq_ofFn {n : ℕ} (k₀ k₁ : Fin n → ℕ)
    (q : Fin n → ScreeningRadius) (c₀ : ∀ i, Fin (k₀ i) → UnitTorus)
    (c₁ : ∀ i, Fin (k₁ i) → UnitTorus) :
    physicalCountedPoissonCentres k₀ k₁ q c₀ c₁ = List.ofFn
      (fun i ↦ (q i,candidateMk (k₀ i) (c₀ i),candidateMk (k₁ i) (c₁ i))) := by
  induction n with
  | zero => simp [physicalCountedPoissonCentres]
  | succ n ih =>
      rw [List.ofFn_succ, physicalCountedPoissonCentres, ih]
      rfl

def physicalCountedPoissonRawMarks : {n : ℕ} → (k₀ k₁ : Fin n → ℕ) →
    (q : Fin n → ScreeningRadius) → (c₀ : ∀ i, Fin (k₀ i) → UnitTorus) →
    (c₁ : ∀ i, Fin (k₁ i) → UnitTorus) →
    ((∀ i, Fin (k₀ i) → ℝ × ℝ) × (∀ i, Fin (k₁ i) → ℝ)) →
      PhysicalRawScheduleMarks (physicalCountedPoissonCentres k₀ k₁ q c₀ c₁)
  | 0,_,_,_,_,_,_ => ()
  | _+1,k₀,k₁,q,c₀,c₁,u =>
      (physicalRawLabelArray (u.1 0,u.2 0),
        physicalCountedPoissonRawMarks (k₀ ∘ Fin.succ) (k₁ ∘ Fin.succ) (q ∘ Fin.succ)
          (fun i ↦ c₀ i.succ) (fun i ↦ c₁ i.succ) (fun i ↦ u.1 i.succ,fun i ↦ u.2 i.succ))

set_option maxHeartbeats 1300000 in
theorem measurePreserving_physicalCountedPoissonRawMarks
    {n : ℕ} (k₀ k₁ : Fin n → ℕ) (q : Fin n → ScreeningRadius)
    (c₀ : ∀ i, Fin (k₀ i) → UnitTorus) (c₁ : ∀ i, Fin (k₁ i) → UnitTorus) :
    let ν := ActivationDecisionTree.uniformMark
    MeasurePreserving (physicalCountedPoissonRawMarks k₀ k₁ q c₀ c₁)
      ((Measure.pi fun i ↦ Measure.pi fun _ : Fin (k₀ i) ↦ ν.prod ν).prod
        (Measure.pi fun i ↦ Measure.pi fun _ : Fin (k₁ i) ↦ ν))
      (physicalRawScheduleMarkLaw (physicalCountedPoissonCentres k₀ k₁ q c₀ c₁)) := by
  intro ν
  letI : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure ActivationDecisionTree.uniformMark)
  induction n with
  | zero =>
      let μ₀ (i : Fin 0) := Measure.pi fun _ : Fin (k₀ i) ↦ ν.prod ν
      let μ₁ (i : Fin 0) := Measure.pi fun _ : Fin (k₁ i) ↦ ν
      letI : ∀ i, IsProbabilityMeasure (μ₀ i) := fun i ↦ i.elim0
      letI : ∀ i, IsProbabilityMeasure (μ₁ i) := fun i ↦ i.elim0
      letI : IsProbabilityMeasure (Measure.pi μ₀) := Measure.pi.instIsProbabilityMeasure _
      letI : IsProbabilityMeasure (Measure.pi μ₁) := Measure.pi.instIsProbabilityMeasure _
      change MeasurePreserving (fun _ ↦ ()) ((Measure.pi μ₀).prod (Measure.pi μ₁)) (Measure.dirac ())
      exact ⟨measurable_const,by rw [Measure.map_const,measure_univ,one_smul]⟩
  | succ n ih =>
      let μ₀ (i : Fin (n+1)) := Measure.pi fun _ : Fin (k₀ i) ↦ ν.prod ν
      let μ₁ (i : Fin (n+1)) := Measure.pi fun _ : Fin (k₁ i) ↦ ν
      let A₀ (i : Fin (n+1)) := Fin (k₀ i) → ℝ × ℝ
      let A₁ (i : Fin (n+1)) := Fin (k₁ i) → ℝ
      let A (i : Fin (n+1)) := A₀ i × A₁ i
      have hB := (measurePreserving_poissonConditioningDepSplitEquiv μ₀ μ₁).symm
        (poissonConditioningDepSplitEquiv A₀ A₁)
      have hS := measurePreserving_piFinSuccAbove (α := A) (fun i ↦ (μ₀ i).prod (μ₁ i)) 0
      have hFirst := measurePreserving_physicalRawLabelArray (k₀ 0) (k₁ 0)
      have hSplitRest := measurePreserving_poissonConditioningDepSplitEquiv
        (fun i : Fin n ↦ μ₀ i.succ) (fun i : Fin n ↦ μ₁ i.succ)
      have hNext := ih (k₀ ∘ Fin.succ) (k₁ ∘ Fin.succ) (q ∘ Fin.succ)
        (fun i ↦ c₀ i.succ) (fun i ↦ c₁ i.succ)
      have hS' : MeasurePreserving
          (fun u : (∀ i, A i) ↦ (u 0, fun i : Fin n ↦ u i.succ))
          (Measure.pi fun i ↦ (μ₀ i).prod (μ₁ i))
          (((μ₀ 0).prod (μ₁ 0)).prod (Measure.pi fun i : Fin n ↦ (μ₀ i.succ).prod (μ₁ i.succ))) := by
        simpa only [MeasurableEquiv.piFinSuccAbove,MeasurableEquiv.coe_mk,Fin.succAbove_zero_apply] using hS
      exact (hFirst.prod (hNext.comp hSplitRest)).comp (hS'.comp hB)

theorem measurePreserving_physicalCountedCoupledMarkTable
    {n : ℕ} (k₀ k₁ : Fin n → ℕ) (q : Fin n → ScreeningRadius)
    (c₀ : ∀ i, Fin (k₀ i) → UnitTorus) (c₁ : ∀ i, Fin (k₁ i) → UnitTorus)
    (z : UnitTorus) (A : Set UnitTorus) (R : ℝ) :
    let ν := ActivationDecisionTree.uniformMark
    let ss := physicalCountedPoissonCentres k₀ k₁ q c₀ c₁
    MeasurePreserving
      (physicalRawCoupledScheduleMarkTable z A R ss ∘ physicalCountedPoissonRawMarks k₀ k₁ q c₀ c₁)
      ((Measure.pi fun i ↦ Measure.pi fun _ : Fin (k₀ i) ↦ ν.prod ν).prod
        (Measure.pi fun i ↦ Measure.pi fun _ : Fin (k₁ i) ↦ ν))
      (PhysicalCoupledLocationStage.historyMarkLaw (physicalCoupledPoissonSchedule z A R ss)) := by
  intro ν ss
  exact (measurePreserving_physicalRawCoupledScheduleMarkTable z A R ss).comp
    (measurePreserving_physicalCountedPoissonRawMarks k₀ k₁ q c₀ c₁)

end
end FixedMass
