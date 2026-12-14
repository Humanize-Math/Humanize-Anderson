import FixedMass.PhysicalLocalScoreCounts
import FixedMass.PhysicalCoupledRealizedMarginals

/-! Each history score is bounded by the geometric count of genuinely
rare centres of its actual marked marginal path. -/

open Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal FixedMass NNReal

namespace FixedMass
noncomputable section

local instance physicalCoupledGeometricScore_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def physicalGeometricRareCountStep {Ω : Type*} [MeasurableSpace Ω]
    (m : ℝ) (hm : 0 < m) (q : ScreeningRadius) (U : ScreeningPotentialSection Ω)
    (w : UnitTorusCandidate) (p : Ω) (E : Set UnitTorus) : ℝ := by
  classical
  exact ∑ i : Fin w.1, if (w.2 i).1 ∈ E ∧
    screeningEnergy m hm q U p (w.2 i).1 < 5*q.delta then 1 else 0

def physicalGeometricRareCountPath {Ω : Type*} [MeasurableSpace Ω]
    (m : ℝ) (hm : 0 < m) (r : ℝ) (p : Ω) (E : Set UnitTorus) :
    List (ScreeningStep Ω) → ScreeningPotentialSection Ω → ℝ
  | [],_ => 0
  | s::ss,U =>
      (s.radius.radius/r)^2*physicalGeometricRareCountStep m hm s.radius U (s.candidates p) p E +
        physicalGeometricRareCountPath m hm r p E ss
          (U.advance m hm s.radius s.candidates s.measurable_candidates)

theorem physicalGeometricRareCountPath_append {Ω : Type*} [MeasurableSpace Ω]
    (m : ℝ) (hm : 0 < m) (r : ℝ) (p : Ω) (E : Set UnitTorus)
    (ss tt : List (ScreeningStep Ω)) (U : ScreeningPotentialSection Ω) :
    physicalGeometricRareCountPath m hm r p E (ss++tt) U =
      physicalGeometricRareCountPath m hm r p E ss U +
        physicalGeometricRareCountPath m hm r p E tt (physicalScreeningPath m hm U ss) := by
  induction ss generalizing U with
  | nil => simp [physicalGeometricRareCountPath,physicalScreeningPath]
  | cons s ss ih =>
      simp only [List.cons_append,physicalGeometricRareCountPath,physicalScreeningPath,ih,add_assoc]

theorem physicalGeometricRareCountPath_reindex {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (m : ℝ) (hm : 0 < m) (r : ℝ) (p : Ξ) (E : Set UnitTorus)
    (ss : List (ScreeningStep Ω)) (U : ScreeningPotentialSection Ω) (F : Ξ → Ω) (hF : Measurable F) :
    physicalGeometricRareCountPath m hm r p E (ss.map fun s ↦ s.reindex F hF) (U.reindex F hF) =
      physicalGeometricRareCountPath m hm r (F p) E ss U := by
  induction ss generalizing U with
  | nil => rfl
  | cons s ss ih =>
      rw [List.map_cons,physicalGeometricRareCountPath,physicalGeometricRareCountPath,
        ScreeningPotentialSection.advance_reindex,ih]
      rfl

set_option maxHeartbeats 1300000 in
theorem physicalGeometricRareCountPath_eq_of_reordering
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (m : ℝ) (hm : 0 < m) (r : ℝ) (p : Ω) (q : Ξ) (E : Set UnitTorus)
    (ss : List (ScreeningStep Ω)) (tt : List (ScreeningStep Ξ))
    (U : ScreeningPotentialSection Ω) (V : ScreeningPotentialSection Ξ)
    (hUV : ∀ x : UnitTorus, U.value (p,x) = V.value (q,x))
    (hSteps : List.Forall₂ (fun s t ↦ s.radius = t.radius ∧ (s.candidates p).sameEntries (t.candidates q) ∧
      ∀ F : UnitTorus × ℝ → ℝ, (∑ i : Fin (s.candidates p).1, F ((s.candidates p).2 i)) =
        ∑ i : Fin (t.candidates q).1, F ((t.candidates q).2 i)) ss tt) :
    physicalGeometricRareCountPath m hm r p E ss U = physicalGeometricRareCountPath m hm r q E tt V := by
  classical
  induction hSteps generalizing U V with
  | nil => rfl
  | @cons s t ss tt hHead hTail ih =>
      have hSE (x : UnitTorus) : screeningEnergy m hm s.radius U p x = screeningEnergy m hm s.radius V q x :=
        screeningEnergy_eq_of_agree m hm s.radius U V p q x (fun y _ ↦ hUV y)
      have hAdvance (x : UnitTorus) :
          (U.advance m hm s.radius s.candidates s.measurable_candidates).value (p,x) =
            (V.advance m hm t.radius t.candidates t.measurable_candidates).value (q,x) := by
        have h := physicalScreeningIncrement_eq_on_ball_of_sameEntries m hm s.radius U V
          s.candidates t.candidates p q x 0 (fun y _ ↦ hUV y) (hHead.2.1.restrict _)
          (Metric.mem_closedBall_self le_rfl)
        change U.value (p,x)-physicalScreeningIncrement m hm s.radius U s.candidates (p,x) =
          V.value (q,x)-physicalScreeningIncrement m hm t.radius V t.candidates (q,x)
        rw [← hHead.1,h,hUV x]
      rw [physicalGeometricRareCountPath,physicalGeometricRareCountPath,ih _ _ hAdvance]
      congr 1
      rw [← hHead.1,physicalGeometricRareCountStep,physicalGeometricRareCountStep]
      simp_rw [hSE]
      exact congrArg (((s.radius.radius/r)^2)* ·) (hHead.2.2 fun x ↦ if x.1 ∈ E ∧
        screeningEnergy m hm s.radius V q x.1 < 5*s.radius.delta then 1 else 0)

namespace PhysicalCoupledLocationStage

theorem historyGeometricRareCount_le_markedPath
    (m : ℝ) (hm : 0 < m) (z : UnitTorus) (M t r : ℝ) (E : Set UnitTorus)
    (ss : List ScreeningLocationStage) (U : ScreeningPotentialSection ℝ) (u : ScreeningLocationMarks ss)
    (hE : ∀ s ∈ ss, Metric.closedBall z (M+s.radius.width/2) ⊆ E) :
    historyGeometricRareCount m hm z M t r ss U (realizedScreeningLocationHistory m hm t ss U u) ≤
      physicalGeometricRareCountPath m hm r t E (screeningLocationMarkedSteps ss u) U := by
  classical
  suffices H : ∀ (V : ScreeningPotentialSection ℝ), (∀ x : UnitTorus, U.value (t,x) = V.value (t,x)) →
      historyGeometricRareCount m hm z M t r ss U (realizedScreeningLocationHistory m hm t ss U u) ≤
        physicalGeometricRareCountPath m hm r t E (screeningLocationMarkedSteps ss u) V from
    H U (fun _ ↦ rfl)
  induction ss generalizing U with
  | nil => intro V hV; exact le_rfl
  | cons s ss ih =>
      intro V hV
      let a := s.activePattern m hm U t u.1
      let U' := U.advanceFixedPattern m hm s a
      let V' := V.advance m hm s.radius (fun _ : ℝ ↦ s.marked u.1) measurable_const
      have hUV (x : UnitTorus) : U'.value (t,x) = V'.value (t,x) :=
        (screeningLocationMarkedSteps_value_eq_realizedHistory m hm [s] V U t
          (u.1,()) (fun y ↦ (hV y).symm) x).symm
      have hT := ih U' u.2 (fun p hp ↦ hE p (List.mem_cons_of_mem _ hp)) V' hUV
      have hH : localStageRareCount s m hm U z M t ≤
          physicalGeometricRareCountStep m hm s.radius V (s.marked u.1) t E := by
        unfold localStageRareCount physicalGeometricRareCountStep
        apply Finset.sum_le_sum
        intro i _
        have hRel : screeningEnergy m hm s.radius U t (s.centre i) =
            screeningEnergy m hm s.radius V t (s.centre i) :=
          screeningEnergy_eq_of_agree m hm s.radius U V t t (s.centre i) (fun y _ ↦ hV y)
        change (if M+s.radius.width/2 < dist (s.centre i) z then 0 else
          (physicalActivationScoreEvent m hm s.radius U (s.centre i)).indicator (fun _ ↦ (1 : ℝ)) t) ≤
          (if s.centre i ∈ E ∧ screeningEnergy m hm s.radius V t (s.centre i) < 5*s.radius.delta then 1 else 0)
        by_cases hFar : M+s.radius.width/2 < dist (s.centre i) z
        · rw [if_pos hFar]
          split <;> norm_num
        · rw [if_neg hFar]
          by_cases hRare : s.centre i ∈ E ∧
              screeningEnergy m hm s.radius V t (s.centre i) < 5*s.radius.delta
          · rw [if_pos hRare]
            by_cases ht : t ∈ physicalActivationScoreEvent m hm s.radius U (s.centre i)
            · rw [indicator_of_mem ht]
            · rw [indicator_of_not_mem ht]; exact zero_le_one
          · rw [if_neg hRare]
            have hz : s.centre i ∈ E := hE s (List.mem_cons_self ..) (Metric.mem_closedBall.mpr (le_of_not_gt hFar))
            have hNot : t ∉ physicalActivationScoreEvent m hm s.radius U (s.centre i) := by
              intro ht
              change screeningEnergy m hm s.radius U t (s.centre i) < 5*s.radius.delta at ht
              exact hRare ⟨hz,hRel ▸ ht⟩
            rw [indicator_of_not_mem hNot]
      exact add_le_add (mul_le_mul_of_nonneg_left hH (sq_nonneg _)) hT

theorem coupled_relative_score_le_actual_geometric_counts
    (A L m : ℝ) (hm : 0 < m) (K : ℝ≥0) (z : UnitTorus) (M t r C : ℝ) (hC₀ : 0 ≤ C)
    (E : Set UnitTorus) (ss : List PhysicalCoupledLocationStage) (U V : ScreeningPotentialSection ℝ)
    (u : HistoryMarks ss) (hShared : SharedInputs m hm t t ss U V)
    (hC : ∀ s ∈ ss, localStageScoreFactor s.radius K A L ≤ C*(s.radius.radius/r)^2)
    (hE : ∀ s ∈ ss, Metric.closedBall z (M+s.radius.width/2) ⊆ E) :
    let b := realizedHistory m hm t t ss U V u
    historyRelativeRareCount A L m hm K z M t (ss.map left) U (leftHistory ss b) +
      historyRelativeRareCount A L m hm K z M t (ss.map right) V (rightHistory ss b) ≤
    C*(physicalGeometricRareCountPath m hm r t E (screeningLocationMarkedSteps (ss.map left) (leftHistoryMarks ss u)) U +
      physicalGeometricRareCountPath m hm r t E (screeningLocationMarkedSteps (ss.map right) (rightHistoryMarks ss u)) V) := by
  intro b
  have hCl (s : ScreeningLocationStage) (hs : s ∈ ss.map left) :
      localStageScoreFactor s.radius K A L ≤ C*(s.radius.radius/r)^2 := by
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hs
    exact hC w hw
  have hCr (s : ScreeningLocationStage) (hs : s ∈ ss.map right) :
      localStageScoreFactor s.radius K A L ≤ C*(s.radius.radius/r)^2 := by
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hs
    exact hC w hw
  have hEl (s : ScreeningLocationStage) (hs : s ∈ ss.map left) :
      Metric.closedBall z (M+s.radius.width/2) ⊆ E := by
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hs
    exact hE w hw
  have hEr (s : ScreeningLocationStage) (hs : s ∈ ss.map right) :
      Metric.closedBall z (M+s.radius.width/2) ⊆ E := by
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hs
    exact hE w hw
  have hl := historyGeometricRareCount_le_markedPath m hm z M t r E (ss.map left) U (leftHistoryMarks ss u) hEl
  have hr := historyGeometricRareCount_le_markedPath m hm z M t r E (ss.map right) V (rightHistoryMarks ss u) hEr
  rw [← leftHistory_realizedHistory_eq m hm t t ss U V u] at hl
  rw [← rightHistory_realizedHistory_eq m hm t t ss U V hShared u] at hr
  rw [mul_add]
  exact add_le_add
    ((historyRelativeRareCount_le_geometric A L m hm K z M t r C (ss.map left) U (leftHistory ss b) hCl).trans
      (mul_le_mul_of_nonneg_left hl hC₀))
    ((historyRelativeRareCount_le_geometric A L m hm K z M t r C (ss.map right) V (rightHistory ss b) hCr).trans
      (mul_le_mul_of_nonneg_left hr hC₀))

end PhysicalCoupledLocationStage
end
end FixedMass
