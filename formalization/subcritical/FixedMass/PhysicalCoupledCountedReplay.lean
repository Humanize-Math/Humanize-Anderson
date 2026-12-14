import FixedMass.PhysicalCoupledCountedMarks
import FixedMass.PhysicalCoupledRealizedMarginals
import FixedMass.PhysicalCoupledRawScheduleLaw

/-! Conditional mark projection preserves the actual left and right
candidate entries at every radius in their screening order. -/

open Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal NNReal

namespace FixedMass
noncomputable section

def physicalCoupledStageRegionRadius : {n : ℕ} → ℝ → (Fin n → ScreeningRadius) → Fin n → ℝ
  | 0,_,_,i => i.elim0
  | _+1,R,q,i => Fin.cases (R+max 0 ((q 0).width/2))
      (physicalCoupledStageRegionRadius (R+max 0 ((q 0).width/2)+(q 0).inputReach) (q ∘ Fin.succ)) i

theorem physicalCoupledStageRegionRadius_le
    {n : ℕ} (R : ℝ) (q : Fin n → ScreeningRadius) (i : Fin n) :
    R ≤ physicalCoupledStageRegionRadius R q i := by
  induction n generalizing R with
  | zero => exact Fin.elim0 i
  | succ n ih =>
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · exact le_add_of_nonneg_right (le_max_left _ _)
      · exact (le_add_of_nonneg_right (le_max_left _ _)).trans
          ((le_add_of_nonneg_right (q 0).inputReach_nonneg).trans
            (ih _ (q ∘ Fin.succ) j))

set_option maxHeartbeats 1500000 in
theorem physicalCountedCoupledMarkTable_replays_with_multiplicities
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (k₀ k₁ : Fin n → ℕ) (q : Fin n → ScreeningRadius)
    (c₀ : ∀ i, Fin (k₀ i) → UnitTorus) (c₁ : ∀ i, Fin (k₁ i) → UnitTorus)
    (m₀ : ∀ i, Fin (k₀ i) → ℝ × ℝ) (m₁ : ∀ i, Fin (k₁ i) → ℝ)
    (z : UnitTorus) (A : Set UnitTorus) (R : ℝ) (hA : A ⊆ Metric.closedBall z R) (ω : Ω) :
    let c := physicalCountedPoissonCentres k₀ k₁ q c₀ c₁
    let ss := physicalCoupledPoissonSchedule z A R c
    let marks := physicalRawCoupledScheduleMarkTable z A R c (physicalCountedPoissonRawMarks k₀ k₁ q c₀ c₁ (m₀,m₁))
    let w₀ := unitTorusPoissonScheduleAtCountsWithMarks k₀ c₀ m₀
    let w₁ := unitTorusPoissonScheduleAtCountsWithMarks k₁ c₁ m₁
    let l := physicalRawOriginalSchedule w₀
    let r := physicalRawReplacementSchedule A (fun i ↦ Metric.closedBall z (physicalCoupledStageRegionRadius R q i)) (w₀,w₁)
    List.Forall₂ (fun s t : ScreeningStep Ω ↦ s.radius = t.radius ∧ (s.candidates ω).sameEntries (t.candidates ω) ∧
      ∀ F : UnitTorus × ℝ → ℝ, (∑ i : Fin (s.candidates ω).1, F ((s.candidates ω).2 i)) =
        ∑ i : Fin (t.candidates ω).1, F ((t.candidates ω).2 i))
        (screeningLocationMarkedSteps (ss.map PhysicalCoupledLocationStage.left)
          (PhysicalCoupledLocationStage.leftHistoryMarks ss marks))
        (List.ofFn fun i ↦ ⟨q i,fun _ ↦ l i,measurable_const⟩) ∧
      List.Forall₂ (fun s t : ScreeningStep Ω ↦ s.radius = t.radius ∧ (s.candidates ω).sameEntries (t.candidates ω) ∧
        ∀ F : UnitTorus × ℝ → ℝ, (∑ i : Fin (s.candidates ω).1, F ((s.candidates ω).2 i)) =
          ∑ i : Fin (t.candidates ω).1, F ((t.candidates ω).2 i))
        (screeningLocationMarkedSteps (ss.map PhysicalCoupledLocationStage.right)
          (PhysicalCoupledLocationStage.rightHistoryMarks ss marks))
        (List.ofFn fun i ↦ ⟨q i,fun _ ↦ r i,measurable_const⟩) := by
  induction n generalizing R with
  | zero =>
      intro c ss marks w₀ w₁ l r
      exact ⟨List.Forall₂.nil,List.Forall₂.nil⟩
  | succ n ih =>
      intro c ss marks w₀ w₁ l r
      let S := R+max 0 ((q 0).width/2)
      have hAS : A ⊆ Metric.closedBall z S :=
        hA.trans (Metric.closedBall_subset_closedBall (le_add_of_nonneg_right (le_max_left _ _)))
      have hNext : A ⊆ Metric.closedBall z (S+(q 0).inputReach) :=
        hAS.trans (Metric.closedBall_subset_closedBall (le_add_of_nonneg_right (q 0).inputReach_nonneg))
      have hTail := ih (k₀ ∘ Fin.succ) (k₁ ∘ Fin.succ) (q ∘ Fin.succ)
        (fun i ↦ c₀ i.succ) (fun i ↦ c₁ i.succ) (fun i ↦ m₀ i.succ) (fun i ↦ m₁ i.succ)
        (S+(q 0).inputReach) hNext
      let a := candidateMk (k₀ 0) (c₀ 0)
      let b := candidateMk (k₁ 0) (c₁ 0)
      let u := physicalRawLabelArray (m₀ 0,m₁ 0)
      let T := physicalCoupledPoissonCentres (q 0) A (Metric.closedBall z S) a b
      let v := physicalRawCoupledMarkTable (q 0) A (Metric.closedBall z S) a b u
      have hL : (T.left.marked (Fin.addCases v.1.1 v.2)).sameEntries (l 0) := by
        have h := physicalRawCoupledMarkTable_left_eq_grouped (q 0) A (Metric.closedBall z S) a b u
        change T.left.marked (Fin.addCases v.1.1 v.2) = _ at h
        rw [h]
        intro p
        exact exists_groupedCandidates_iff (Prod.fst ⁻¹' Metric.closedBall z S) (l 0) p
      have hR : (T.right.marked (Fin.addCases v.1.2 v.2)).sameEntries (r 0) := by
        exact physicalRawCoupledMarkTable_right_sameEntries_resampling (q 0) A
          (Metric.closedBall z S) hAS a b u
      have hSL (F : UnitTorus × ℝ → ℝ) :
          (∑ i : Fin (T.left.marked (Fin.addCases v.1.1 v.2)).1,
            F ((T.left.marked (Fin.addCases v.1.1 v.2)).2 i)) =
          ∑ i : Fin (l 0).1, F ((l 0).2 i) :=
        physicalRawCoupledMarkTable_left_sum_eq_primary (q 0) A (Metric.closedBall z S) a b u F
      have hSR (F : UnitTorus × ℝ → ℝ) :
          (∑ i : Fin (T.right.marked (Fin.addCases v.1.2 v.2)).1,
            F ((T.right.marked (Fin.addCases v.1.2 v.2)).2 i)) =
          ∑ i : Fin (r 0).1, F ((r 0).2 i) :=
        physicalRawCoupledMarkTable_right_sum_eq_resampling (q 0) A (Metric.closedBall z S) hAS a b u F
      constructor
      · rw [List.ofFn_succ]
        exact List.Forall₂.cons ⟨rfl,hL,hSL⟩ hTail.1
      · rw [List.ofFn_succ]
        exact List.Forall₂.cons ⟨rfl,hR,hSR⟩ hTail.2

theorem physicalCountedCoupledMarkTable_replays
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (k₀ k₁ : Fin n → ℕ) (q : Fin n → ScreeningRadius)
    (c₀ : ∀ i, Fin (k₀ i) → UnitTorus) (c₁ : ∀ i, Fin (k₁ i) → UnitTorus)
    (m₀ : ∀ i, Fin (k₀ i) → ℝ × ℝ) (m₁ : ∀ i, Fin (k₁ i) → ℝ)
    (z : UnitTorus) (A : Set UnitTorus) (R : ℝ) (hA : A ⊆ Metric.closedBall z R) (ω : Ω) :
    let c := physicalCountedPoissonCentres k₀ k₁ q c₀ c₁
    let ss := physicalCoupledPoissonSchedule z A R c
    let marks := physicalRawCoupledScheduleMarkTable z A R c (physicalCountedPoissonRawMarks k₀ k₁ q c₀ c₁ (m₀,m₁))
    let w₀ := unitTorusPoissonScheduleAtCountsWithMarks k₀ c₀ m₀
    let w₁ := unitTorusPoissonScheduleAtCountsWithMarks k₁ c₁ m₁
    let l := physicalRawOriginalSchedule w₀
    let r := physicalRawReplacementSchedule A (fun i ↦ Metric.closedBall z (physicalCoupledStageRegionRadius R q i)) (w₀,w₁)
    List.Forall₂ (fun s t : ScreeningStep Ω ↦ s.radius = t.radius ∧ (s.candidates ω).sameEntries (t.candidates ω))
        (screeningLocationMarkedSteps (ss.map PhysicalCoupledLocationStage.left)
          (PhysicalCoupledLocationStage.leftHistoryMarks ss marks))
        (List.ofFn fun i ↦ ⟨q i,fun _ ↦ l i,measurable_const⟩) ∧
      List.Forall₂ (fun s t : ScreeningStep Ω ↦ s.radius = t.radius ∧ (s.candidates ω).sameEntries (t.candidates ω))
        (screeningLocationMarkedSteps (ss.map PhysicalCoupledLocationStage.right)
          (PhysicalCoupledLocationStage.rightHistoryMarks ss marks))
        (List.ofFn fun i ↦ ⟨q i,fun _ ↦ r i,measurable_const⟩) := by
  intro c ss marks w₀ w₁ l r
  have h := physicalCountedCoupledMarkTable_replays_with_multiplicities k₀ k₁ q c₀ c₁ m₀ m₁ z A R hA ω
  exact ⟨h.1.imp (fun _ _ h' ↦ ⟨h'.1,h'.2.1⟩),h.2.imp (fun _ _ h' ↦ ⟨h'.1,h'.2.1⟩)⟩

end
end FixedMass
