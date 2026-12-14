import FixedMass.PhysicalCoupledCountedReplay
import FixedMass.PhysicalCoupledLocalOperators
import FixedMass.PhysicalCoupledFinalHistory

/-! Separate the actual complete prefix from the coupled candidate-only
last stage inside a physical count fibre. -/

open Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal NNReal

namespace FixedMass
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

theorem physicalCoupledPoissonSchedule_append
    (z : UnitTorus) (A : Set UnitTorus) (R : ℝ)
    (ss tt : List (ScreeningRadius × CandidateConfiguration UnitTorus × CandidateConfiguration UnitTorus)) :
    physicalCoupledPoissonSchedule z A R (ss++tt) =
      physicalCoupledPoissonSchedule z A R ss ++ physicalCoupledPoissonSchedule z A
        (PhysicalCoupledLocationStage.exteriorRadius (physicalCoupledPoissonSchedule z A R ss) R) tt := by
  induction ss generalizing R with
  | nil => rfl
  | cons s ss ih =>
      rcases s with ⟨q,w₀,w₁⟩
      simp only [List.cons_append,physicalCoupledPoissonSchedule,PhysicalCoupledLocationStage.exteriorRadius]
      exact congrArg (List.cons _) (ih _)

theorem physicalCountedPoissonCentres_castSucc_append
    {n : ℕ} (k₀ k₁ : Fin (n+1) → ℕ) (q : Fin (n+1) → ScreeningRadius)
    (c₀ : ∀ i, Fin (k₀ i) → UnitTorus) (c₁ : ∀ i, Fin (k₁ i) → UnitTorus) :
    physicalCountedPoissonCentres k₀ k₁ q c₀ c₁ =
      physicalCountedPoissonCentres (k₀ ∘ Fin.castSucc) (k₁ ∘ Fin.castSucc) (q ∘ Fin.castSucc)
        (fun i ↦ c₀ i.castSucc) (fun i ↦ c₁ i.castSucc) ++
      [(q (Fin.last n),candidateMk (k₀ (Fin.last n)) (c₀ (Fin.last n)),
        candidateMk (k₁ (Fin.last n)) (c₁ (Fin.last n)))] := by
  simp only [physicalCountedPoissonCentres_eq_ofFn]
  rw [List.ofFn_succ',List.concat_eq_append]
  rfl

namespace PhysicalCoupledLocationStage

theorem leftMarkedSteps_splitLast (s : PhysicalCoupledLocationStage)
    (ss : List PhysicalCoupledLocationStage) (u : HistoryMarks (ss++[s])) :
    let v := splitHistoryMarksLast s ss u
    (screeningLocationMarkedSteps ((ss++[s]).map left) (leftHistoryMarks (ss++[s]) u) : List (ScreeningStep Ω)) =
      screeningLocationMarkedSteps (ss.map left) (leftHistoryMarks ss v.1) ++
        [⟨s.radius,fun _ ↦ s.left.marked (Fin.addCases v.2.1.1 v.2.2),measurable_const⟩] := by
  induction ss with
  | nil => rfl
  | cons a ss ih =>
      exact congrArg (List.cons _) (ih u.2)

theorem rightMarkedSteps_splitLast (s : PhysicalCoupledLocationStage)
    (ss : List PhysicalCoupledLocationStage) (u : HistoryMarks (ss++[s])) :
    let v := splitHistoryMarksLast s ss u
    (screeningLocationMarkedSteps ((ss++[s]).map right) (rightHistoryMarks (ss++[s]) u) : List (ScreeningStep Ω)) =
      screeningLocationMarkedSteps (ss.map right) (rightHistoryMarks ss v.1) ++
        [⟨s.radius,fun _ ↦ s.right.marked (Fin.addCases v.2.1.2 v.2.2),measurable_const⟩] := by
  induction ss with
  | nil => rfl
  | cons a ss ih =>
      exact congrArg (List.cons _) (ih u.2)

end PhysicalCoupledLocationStage

theorem list_forall₂_prefix_and_last {X Y : Type*} {R : X → Y → Prop}
    {ss : List X} {tt : List Y} {a : X} {b : Y} (h : List.Forall₂ R (ss ++ [a]) (tt ++ [b])) :
    List.Forall₂ R ss tt ∧ R a b := by
  have hL : ss.length = tt.length := by simpa using h.length_eq
  have hP := List.forall₂_take_append _ tt [b] h
  have hS := List.forall₂_drop_append _ tt [b] h
  rw [← hL,List.take_left] at hP
  rw [← hL,List.drop_left] at hS
  cases hS with
  | cons h _ => exact ⟨hP,h⟩

end
end FixedMass
