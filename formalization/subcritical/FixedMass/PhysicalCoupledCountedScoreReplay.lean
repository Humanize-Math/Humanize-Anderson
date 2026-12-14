import FixedMass.PhysicalCoupledGeometricScoreSchedule
import FixedMass.PhysicalCoupledCountedSplit
import FixedMass.PhysicalCoupledResidualEnvelope

/-! The conditioned score is controlled by the original and replaced
global geometric counts in the same counted Poisson experiment. -/

open Function MeasureTheory PAM4D Set
open scoped BigOperators ContinuousMap FixedMass NNReal

namespace FixedMass
noncomputable section

local instance physicalCoupledCountedScoreReplay_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1300000 in
theorem physicalGeometricRareCountPath_eq_actual_schedule_of_full_replay
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (m : ℝ) (hm : 0 < m)
    (U : ScreeningPotentialSection ℝ) (V : ScreeningPotentialSection Ω) (q : Fin n → ScreeningRadius)
    (p : Ω) (w : Fin n → UnitTorusCandidate) (t r : ℝ) (E : Set UnitTorus) (ss : List (ScreeningStep ℝ))
    (hU : ∀ x : UnitTorus, U.value (t,x) = V.value (p,x))
    (h : List.Forall₂ (fun a b : ScreeningStep ℝ ↦ a.radius = b.radius ∧ (a.candidates t).sameEntries (b.candidates t) ∧
      ∀ F : UnitTorus × ℝ → ℝ, (∑ i : Fin (a.candidates t).1, F ((a.candidates t).2 i)) =
        ∑ i : Fin (b.candidates t).1, F ((b.candidates t).2 i))
      ss (List.ofFn fun i ↦ ⟨q i,fun _ ↦ w i,measurable_const⟩)) :
    physicalGeometricRareCountPath m hm r t E ss U = physicalScheduleRareCandidateCount m hm V q r E (p,w) := by
  have hL : ss.length = n := by simpa only [List.length_ofFn] using h.length_eq
  have hSteps : List.Forall₂ (fun a b ↦ a.radius = b.radius ∧ (a.candidates t).sameEntries (b.candidates (p,w)) ∧
      ∀ F : UnitTorus × ℝ → ℝ, (∑ i : Fin (a.candidates t).1, F ((a.candidates t).2 i)) =
        ∑ i : Fin (b.candidates (p,w)).1, F ((b.candidates (p,w)).2 i))
      ss (screeningProductSteps q) := by
    refine List.forall₂_of_length_eq_of_get (by simpa only [screeningProductSteps,List.length_ofFn] using hL) ?_
    intro i hi hj
    let f (i : Fin n) : ScreeningStep ℝ := ⟨q i,fun _ ↦ w i,measurable_const⟩
    let f' (i : Fin n) : ScreeningStep (Ω × (Fin n → UnitTorusCandidate)) :=
      ⟨q i,fun u ↦ u.2 i,(measurable_pi_apply i).comp measurable_snd⟩
    have hJ : i < (List.ofFn f).length := by simpa only [List.length_ofFn] using
      (show i < n from by simpa only [screeningProductSteps,List.length_ofFn] using hj)
    have hI := h.get hi hJ
    have hEq : (List.ofFn f).get ⟨i,hJ⟩ = f ⟨i,by simpa only [List.length_ofFn] using hJ⟩ :=
      List.get_ofFn ..
    have hEq' : (screeningProductSteps q).get ⟨i,hj⟩ =
        f' ⟨i,by simpa only [screeningProductSteps,List.length_ofFn] using hj⟩ :=
      List.get_ofFn ..
    change (ss.get ⟨i,hi⟩).radius = ((List.ofFn f).get ⟨i,hJ⟩).radius ∧
      ((ss.get ⟨i,hi⟩).candidates t).sameEntries (((List.ofFn f).get ⟨i,hJ⟩).candidates t) ∧
      ∀ F : UnitTorus × ℝ → ℝ, (∑ j : Fin ((ss.get ⟨i,hi⟩).candidates t).1, F (((ss.get ⟨i,hi⟩).candidates t).2 j)) =
        ∑ j : Fin (((List.ofFn f).get ⟨i,hJ⟩).candidates t).1, F ((((List.ofFn f).get ⟨i,hJ⟩).candidates t).2 j) at hI
    rw [hEq] at hI
    rw [hEq']
    exact hI
  exact (physicalGeometricRareCountPath_eq_of_reordering m hm r t (p,w) E ss _ U
    (V.reindex Prod.fst measurable_fst) hU hSteps).trans
      (physicalGeometricRareCountPath_product_eq_scheduleCount m hm V q r E (p,w))

set_option maxHeartbeats 2000000 in
theorem counted_relative_score_le_actual_residual_geometricScore
    {n : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (strength ε counterterm m : ℝ) (hm : 0 < m) (q : Fin (n+1) → ScreeningRadius)
    (ξ ζ d : C(UnitTorus, ℂ)) (v variance A₀ L M : ℝ) (K : ℝ≥0)
    (k₀ k₁ : Fin (n+1) → ℕ) (c₀ : ∀ i, Fin (k₀ i) → UnitTorus) (c₁ : ∀ i, Fin (k₁ i) → UnitTorus)
    (m₀ : ∀ i, Fin (k₀ i) → ℝ × ℝ) (m₁ : ∀ i, Fin (k₁ i) → ℝ)
    (z : UnitTorus) (A : Set UnitTorus) (R : ℝ) (hA : A ⊆ Metric.closedBall z R)
    (E : Set UnitTorus) (c₀' c₁' : ℝ) (hc₁ : 0 ≤ c₁') :
    let r := (q (Fin.last n)).radius
    let w₀ := unitTorusPoissonScheduleAtCountsWithMarks k₀ c₀ m₀
    let w₁ := unitTorusPoissonScheduleAtCountsWithMarks k₁ c₁ m₁
    let S (i : Fin (n+1)) := Metric.closedBall z (physicalCoupledStageRegionRadius R q i)
    let ss := physicalCountedCoupledPrefix k₀ k₁ q c₀ c₁ z A R ++ [physicalCountedCoupledLast k₀ k₁ q c₀ c₁ z A R]
    let u := physicalCountedCoupledMarkTableSplit k₀ k₁ q c₀ c₁ z A R (m₀,m₁)
    let U := localizedGaussianScreeningInitial hB strength ε counterterm ξ d
    let V := localizedGaussianScreeningInitial hB strength ε counterterm ζ d
    let b := PhysicalCoupledLocationStage.realizedHistory m hm v v ss U V u
    (∀ s ∈ ss, PhysicalCoupledLocationStage.localStageScoreFactor s.radius K A₀ L ≤ c₁'*(s.radius.radius/r)^2) →
    (∀ s ∈ ss, Metric.closedBall z (M+s.radius.width/2) ⊆ E) →
    (physicalActivationScoreConstant (q (Fin.last n)) K : ℝ)*(8+32*Real.exp 2) ≤ c₀' →
    PhysicalCoupledLocationStage.SharedInputs m hm v v ss U V →
    |v| / variance+(physicalActivationScoreConstant (q (Fin.last n)) K : ℝ)*(8+32*Real.exp 2) +
      PhysicalCoupledLocationStage.historyRelativeRareCount A₀ L m hm K z M v
        (ss.map PhysicalCoupledLocationStage.left) U (PhysicalCoupledLocationStage.leftHistory ss b) +
      PhysicalCoupledLocationStage.historyRelativeRareCount A₀ L m hm K z M v
        (ss.map PhysicalCoupledLocationStage.right) V (PhysicalCoupledLocationStage.rightHistory ss b) ≤
      physicalResidualGeometricScore hB strength ε counterterm m hm q r variance c₀' c₁' d A S E
        (((ξ,ζ),v),(w₀,w₁)) := by
  intro r w₀ w₁ S ss u U V b hC hE hQ hShared
  let w := physicalRawOriginalSchedule w₀
  let w' := physicalRawReplacementSchedule A S (w₀,w₁)
  let rawMarks := physicalRawCoupledScheduleMarkTable z A R (physicalCountedPoissonCentres k₀ k₁ q c₀ c₁)
    (physicalCountedPoissonRawMarks k₀ k₁ q c₀ c₁ (m₀,m₁))
  have hReplay := physicalCountedCoupledMarkTable_replays_with_multiplicities k₀ k₁ q c₀ c₁ m₀ m₁ z A R hA v
  have hL := hReplay.1
  have hR := hReplay.2
  have hCL := PhysicalCoupledLocationStage.leftMarkedSteps_castMarks (Ω := ℝ)
    (physicalCountedCoupledSchedule_split k₀ k₁ q c₀ c₁ z A R) rawMarks
  have hCR := PhysicalCoupledLocationStage.rightMarkedSteps_castMarks (Ω := ℝ)
    (physicalCountedCoupledSchedule_split k₀ k₁ q c₀ c₁ z A R) rawMarks
  rw [← hCL] at hL
  rw [← hCR] at hR
  let P := clampedScreeningInitial hB strength ε counterterm
    (id : C(UnitTorus, ℂ) → C(UnitTorus, ℂ)) measurable_id
  have hRefL := physicalGeometricRareCountPath_eq_actual_schedule_of_full_replay m hm U P q
    (ξ+(v : ℂ) • d) w v r E _ (fun _ ↦ rfl) hL
  have hRefR := physicalGeometricRareCountPath_eq_actual_schedule_of_full_replay m hm V P q
    (ζ+(v : ℂ) • d) w' v r E _ (fun _ ↦ rfl) hR
  have hBound := PhysicalCoupledLocationStage.coupled_relative_score_le_actual_geometric_counts
    A₀ L m hm K z M v r c₁' hc₁ E ss U V u hShared hC hE
  change physicalGeometricRareCountPath m hm r v E
    (screeningLocationMarkedSteps (ss.map PhysicalCoupledLocationStage.left)
      (PhysicalCoupledLocationStage.leftHistoryMarks ss u)) U = _ at hRefL
  change physicalGeometricRareCountPath m hm r v E
    (screeningLocationMarkedSteps (ss.map PhysicalCoupledLocationStage.right)
      (PhysicalCoupledLocationStage.rightHistoryMarks ss u)) V = _ at hRefR
  rw [hRefL,hRefR] at hBound
  change |v| / variance+_+_+_ ≤ |v| / variance+c₀'+c₁'*
    (physicalScheduleRareCandidateCount m hm P q r E (ξ+(v : ℂ) • d,w) +
      physicalScheduleRareCandidateCount m hm P q r E (ζ+(v : ℂ) • d,w'))
  linarith only [hQ,hBound]

end
end FixedMass
