import FixedMass.PhysicalCoupledCountedLast

/-! The genuine conditional mark table for a counted physical schedule,
with the last candidate-only stage exposed explicitly. -/

open Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal NNReal

namespace FixedMass
noncomputable section

def physicalCountedCoupledPrefix {n : ℕ} (k₀ k₁ : Fin (n+1) → ℕ)
    (q : Fin (n+1) → ScreeningRadius) (c₀ : ∀ i, Fin (k₀ i) → UnitTorus) (c₁ : ∀ i, Fin (k₁ i) → UnitTorus)
    (z : UnitTorus) (A : Set UnitTorus) (R : ℝ) : List PhysicalCoupledLocationStage :=
  physicalCoupledPoissonSchedule z A R
    (physicalCountedPoissonCentres (k₀ ∘ Fin.castSucc) (k₁ ∘ Fin.castSucc) (q ∘ Fin.castSucc)
      (fun i ↦ c₀ i.castSucc) (fun i ↦ c₁ i.castSucc))

def physicalCountedCoupledLast {n : ℕ} (k₀ k₁ : Fin (n+1) → ℕ)
    (q : Fin (n+1) → ScreeningRadius) (c₀ : ∀ i, Fin (k₀ i) → UnitTorus) (c₁ : ∀ i, Fin (k₁ i) → UnitTorus)
    (z : UnitTorus) (A : Set UnitTorus) (R : ℝ) : PhysicalCoupledLocationStage :=
  let ss := physicalCountedCoupledPrefix k₀ k₁ q c₀ c₁ z A R
  let s := q (Fin.last n)
  let T := PhysicalCoupledLocationStage.exteriorRadius ss R+max 0 (s.width/2)
  physicalCoupledPoissonCentres s A (Metric.closedBall z T)
    (candidateMk (k₀ (Fin.last n)) (c₀ (Fin.last n))) (candidateMk (k₁ (Fin.last n)) (c₁ (Fin.last n)))

theorem physicalCountedCoupledSchedule_split {n : ℕ} (k₀ k₁ : Fin (n+1) → ℕ)
    (q : Fin (n+1) → ScreeningRadius) (c₀ : ∀ i, Fin (k₀ i) → UnitTorus) (c₁ : ∀ i, Fin (k₁ i) → UnitTorus)
    (z : UnitTorus) (A : Set UnitTorus) (R : ℝ) :
    physicalCoupledPoissonSchedule z A R (physicalCountedPoissonCentres k₀ k₁ q c₀ c₁) =
      physicalCountedCoupledPrefix k₀ k₁ q c₀ c₁ z A R ++ [physicalCountedCoupledLast k₀ k₁ q c₀ c₁ z A R] := by
  rw [physicalCountedPoissonCentres_castSucc_append,physicalCoupledPoissonSchedule_append]
  rfl

namespace PhysicalCoupledLocationStage

def castMarks {ss tt : List PhysicalCoupledLocationStage} (h : ss = tt) : HistoryMarks ss → HistoryMarks tt :=
  by subst tt; exact id

theorem measurePreserving_castMarks {ss tt : List PhysicalCoupledLocationStage} (h : ss = tt) :
    MeasurePreserving (castMarks h) (historyMarkLaw ss) (historyMarkLaw tt) := by
  subst tt
  exact MeasurePreserving.id _

theorem leftMarkedSteps_castMarks {Ω : Type*} [MeasurableSpace Ω]
    {ss tt : List PhysicalCoupledLocationStage} (h : ss = tt) (u : HistoryMarks ss) :
    (screeningLocationMarkedSteps (tt.map left) (leftHistoryMarks tt (castMarks h u)) : List (ScreeningStep Ω)) =
      screeningLocationMarkedSteps (ss.map left) (leftHistoryMarks ss u) := by
  subst tt
  rfl

theorem rightMarkedSteps_castMarks {Ω : Type*} [MeasurableSpace Ω]
    {ss tt : List PhysicalCoupledLocationStage} (h : ss = tt) (u : HistoryMarks ss) :
    (screeningLocationMarkedSteps (tt.map right) (rightHistoryMarks tt (castMarks h u)) : List (ScreeningStep Ω)) =
      screeningLocationMarkedSteps (ss.map right) (rightHistoryMarks ss u) := by
  subst tt
  rfl

end PhysicalCoupledLocationStage

def physicalCountedCoupledMarkTableSplit {n : ℕ} (k₀ k₁ : Fin (n+1) → ℕ)
    (q : Fin (n+1) → ScreeningRadius) (c₀ : ∀ i, Fin (k₀ i) → UnitTorus) (c₁ : ∀ i, Fin (k₁ i) → UnitTorus)
    (z : UnitTorus) (A : Set UnitTorus) (R : ℝ)
    (u : (∀ i, Fin (k₀ i) → ℝ × ℝ) × (∀ i, Fin (k₁ i) → ℝ)) :
    PhysicalCoupledLocationStage.HistoryMarks (physicalCountedCoupledPrefix k₀ k₁ q c₀ c₁ z A R ++
      [physicalCountedCoupledLast k₀ k₁ q c₀ c₁ z A R]) :=
  PhysicalCoupledLocationStage.castMarks (physicalCountedCoupledSchedule_split k₀ k₁ q c₀ c₁ z A R)
    (physicalRawCoupledScheduleMarkTable z A R (physicalCountedPoissonCentres k₀ k₁ q c₀ c₁)
      (physicalCountedPoissonRawMarks k₀ k₁ q c₀ c₁ u))

theorem measurePreserving_physicalCountedCoupledMarkTableSplit
    {n : ℕ} (k₀ k₁ : Fin (n+1) → ℕ) (q : Fin (n+1) → ScreeningRadius)
    (c₀ : ∀ i, Fin (k₀ i) → UnitTorus) (c₁ : ∀ i, Fin (k₁ i) → UnitTorus)
    (z : UnitTorus) (A : Set UnitTorus) (R : ℝ) :
    let ν := ActivationDecisionTree.uniformMark
    MeasurePreserving (physicalCountedCoupledMarkTableSplit k₀ k₁ q c₀ c₁ z A R)
      ((Measure.pi fun i ↦ Measure.pi fun _ : Fin (k₀ i) ↦ ν.prod ν).prod
        (Measure.pi fun i ↦ Measure.pi fun _ : Fin (k₁ i) ↦ ν))
      (PhysicalCoupledLocationStage.historyMarkLaw (physicalCountedCoupledPrefix k₀ k₁ q c₀ c₁ z A R ++
        [physicalCountedCoupledLast k₀ k₁ q c₀ c₁ z A R])) := by
  intro ν
  exact (PhysicalCoupledLocationStage.measurePreserving_castMarks
    (physicalCountedCoupledSchedule_split k₀ k₁ q c₀ c₁ z A R)).comp
    (measurePreserving_physicalCountedCoupledMarkTable k₀ k₁ q c₀ c₁ z A R)

theorem physicalCountedCoupledSchedule_split_locationCondition
    {n : ℕ} (k₀ k₁ : Fin (n+1) → ℕ) (q : Fin (n+1) → ScreeningRadius)
    (c₀ : ∀ i, Fin (k₀ i) → UnitTorus) (c₁ : ∀ i, Fin (k₁ i) → UnitTorus)
    (z : UnitTorus) (A : Set UnitTorus) (R : ℝ) (hA : A ⊆ Metric.closedBall z R) :
    PhysicalCoupledLocationStage.LocationCondition z
      (physicalCountedCoupledPrefix k₀ k₁ q c₀ c₁ z A R ++
        [physicalCountedCoupledLast k₀ k₁ q c₀ c₁ z A R]) R := by
  rw [← physicalCountedCoupledSchedule_split]
  exact physicalCoupledPoissonSchedule_locations z A R hA _

end
end FixedMass
