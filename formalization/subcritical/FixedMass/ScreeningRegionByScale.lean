import FixedMass.ScreeningLocality

/-! Backward localization of candidate centres with the region chosen
separately at each stage of the actual screening path. -/

open Function MeasureTheory PAM4D Set
open scoped BigOperators FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 800000

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]

/-- Candidate reach at this radius plus all the input reaches at
subsequent radii. -/
def screeningScheduleCentreReach : {n : ℕ} → (Fin n → ScreeningRadius) → Fin n → ℝ
  | 0, _, i => i.elim0
  | _ + 1, q, i => Fin.cases
      (screeningScheduleInputReach (q ∘ Fin.succ) + (q 0).centreReach)
      (screeningScheduleCentreReach (q ∘ Fin.succ)) i

private theorem screeningScheduleInputReach_succ {n : ℕ} (q : Fin (n + 1) → ScreeningRadius) :
    screeningScheduleInputReach q =
      (q 0).inputReach + screeningScheduleInputReach (q ∘ Fin.succ) :=
  Fin.sum_univ_succ (fun i ↦ (q i).inputReach)

theorem screeningScheduleCentreReach_le_inputReach {n : ℕ}
    (q : Fin n → ScreeningRadius) (i : Fin n) :
    screeningScheduleCentreReach q i ≤ screeningScheduleInputReach q := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [screeningScheduleInputReach_succ]
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · change screeningScheduleInputReach (q ∘ Fin.succ) + (q 0).centreReach ≤
        (q 0).inputReach + screeningScheduleInputReach (q ∘ Fin.succ)
      rw [add_comm]
      exact add_le_add_right (q 0).centreReach_le_inputReach _
    · exact (ih (q ∘ Fin.succ) j).trans (le_add_of_nonneg_left (q 0).inputReach_nonneg)

/-- The smaller candidate reach at each individual stage is sufficient
to reconstruct the output. -/
theorem physicalScreeningPath_ofFn_eq_on_ball_of_sameEntries {n : ℕ}
    (m : ℝ) (hm : 0 < m) (U : ScreeningPotentialSection Ω) (V : ScreeningPotentialSection Ξ)
    (s : Fin n → ScreeningStep Ω) (t : Fin n → ScreeningStep Ξ)
    (p : Ω) (p' : Ξ) (z : UnitTorus) (R : ℝ)
    (hRadius : ∀ i, (s i).radius = (t i).radius)
    (hLocal : ∀ i, (restrictCandidates
        (screeningCentreRegion z (R + screeningScheduleCentreReach (fun j ↦ (s j).radius) i))
        ((s i).candidates p)).sameEntries (restrictCandidates
          (screeningCentreRegion z (R + screeningScheduleCentreReach (fun j ↦ (s j).radius) i))
          ((t i).candidates p')))
    (hU : ∀ x ∈ Metric.closedBall z (R + screeningScheduleInputReach (fun i ↦ (s i).radius)),
      U.value (p,x) = V.value (p',x)) :
    ∀ x ∈ Metric.closedBall z R,
      (physicalScreeningPath m hm U (List.ofFn s)).value (p,x) =
        (physicalScreeningPath m hm V (List.ofFn t)).value (p',x) := by
  induction n generalizing U V with
  | zero =>
    intro x hx
    simpa [physicalScreeningPath, screeningScheduleInputReach] using
      hU x (by simpa [screeningScheduleInputReach] using hx)
  | succ n ih =>
    let q := fun i ↦ (s i).radius
    let T := screeningScheduleInputReach (q ∘ Fin.succ)
    let r := R + T
    have hR : R + screeningScheduleInputReach q = r + (s 0).radius.inputReach := by
      rw [screeningScheduleInputReach_succ]
      simp only [r, T, q]
      ring
    have hC : R + screeningScheduleCentreReach q 0 = r + (s 0).radius.centreReach := by
      change R + (T + (s 0).radius.centreReach) = (R + T) + (s 0).radius.centreReach
      ring
    have hLocal₀ := hLocal 0
    change (restrictCandidates (screeningCentreRegion z (R + screeningScheduleCentreReach q 0))
      ((s 0).candidates p)).sameEntries (restrictCandidates (screeningCentreRegion z
        (R + screeningScheduleCentreReach q 0)) ((t 0).candidates p')) at hLocal₀
    rw [hC] at hLocal₀
    have hU₀ : ∀ x ∈ Metric.closedBall z (r + (s 0).radius.inputReach),
        U.value (p,x) = V.value (p',x) := by
      rw [← hR]
      exact hU
    have hAdvance : ∀ x ∈ Metric.closedBall z r,
        (U.advance m hm (s 0).radius (s 0).candidates (s 0).measurable_candidates).value (p,x) =
        (V.advance m hm (t 0).radius (t 0).candidates (t 0).measurable_candidates).value (p',x) := by
      intro x hx
      have h := physicalScreeningIncrement_eq_on_ball_of_sameEntries m hm (s 0).radius U V
        (s 0).candidates (t 0).candidates p p' z r hU₀ hLocal₀ hx
      have hx' := Metric.closedBall_subset_closedBall
        (le_add_of_nonneg_right (s 0).radius.inputReach_nonneg) hx
      change U.value (p,x) - physicalScreeningIncrement m hm (s 0).radius U (s 0).candidates (p,x) =
        V.value (p',x) - physicalScreeningIncrement m hm (t 0).radius V (t 0).candidates (p',x)
      rw [← hRadius 0, h, hU₀ x hx']
    rw [List.ofFn_succ, List.ofFn_succ, physicalScreeningPath, physicalScreeningPath]
    exact ih _ _ (s ∘ Fin.succ) (t ∘ Fin.succ) (fun i ↦ hRadius i.succ)
      (fun i ↦ hLocal i.succ) hAdvance

theorem physicalScreeningPath_ofFn_eq_on_ball {n : ℕ}
    (m : ℝ) (hm : 0 < m) (U : ScreeningPotentialSection Ω) (V : ScreeningPotentialSection Ξ)
    (s : Fin n → ScreeningStep Ω) (t : Fin n → ScreeningStep Ξ)
    (p : Ω) (p' : Ξ) (z : UnitTorus) (R : ℝ)
    (hRadius : ∀ i, (s i).radius = (t i).radius)
    (hLocal : ∀ i, restrictCandidates
        (screeningCentreRegion z (R + screeningScheduleCentreReach (fun j ↦ (s j).radius) i))
        ((s i).candidates p) = restrictCandidates
          (screeningCentreRegion z (R + screeningScheduleCentreReach (fun j ↦ (s j).radius) i))
          ((t i).candidates p'))
    (hU : ∀ x ∈ Metric.closedBall z (R + screeningScheduleInputReach (fun i ↦ (s i).radius)),
      U.value (p,x) = V.value (p',x)) :
    ∀ x ∈ Metric.closedBall z R,
      (physicalScreeningPath m hm U (List.ofFn s)).value (p,x) =
        (physicalScreeningPath m hm V (List.ofFn t)).value (p',x) :=
  physicalScreeningPath_ofFn_eq_on_ball_of_sameEntries m hm U V s t p p' z R hRadius
    (fun i ↦ by rw [hLocal i]; exact fun _ ↦ Iff.rfl) hU

theorem physicalScreeningOnProduct_eq_on_ball_of_sameEntries {n : ℕ}
    (m : ℝ) (hm : 0 < m) (U : ScreeningPotentialSection Ω) (V : ScreeningPotentialSection Ξ)
    (q : Fin n → ScreeningRadius) (p : Ω × (Fin n → UnitTorusCandidate))
    (p' : Ξ × (Fin n → UnitTorusCandidate)) (z : UnitTorus) (R : ℝ)
    (hLocal : ∀ i, (restrictCandidates
        (screeningCentreRegion z (R + screeningScheduleCentreReach q i)) (p.2 i)).sameEntries
      (restrictCandidates (screeningCentreRegion z (R + screeningScheduleCentreReach q i)) (p'.2 i)))
    (hInitial : ∀ x ∈ Metric.closedBall z (R + screeningScheduleInputReach q),
      U.value (p.1,x) = V.value (p'.1,x)) :
    ∀ x ∈ Metric.closedBall z R,
      (physicalScreeningOnProduct m hm U q).value (p,x) =
        (physicalScreeningOnProduct m hm V q).value (p',x) := by
  apply physicalScreeningPath_ofFn_eq_on_ball_of_sameEntries m hm _ _ _ _ _ _ z R
  · intro i
    rfl
  · exact hLocal
  · exact hInitial

/-- Replace the initial sample outside its enlarged ball and restrict
each candidate list to an arbitrary Borel set containing the reach at
that stage. -/
theorem physicalScreeningOnProduct_eq_regionalByScale {n : ℕ}
    (m : ℝ) (hm : 0 < m) (U : ScreeningPotentialSection Ω) (V : ScreeningPotentialSection Ξ)
    (q : Fin n → ScreeningRadius)
    (p : Ω × (Fin n → UnitTorusCandidate)) (p' : Ξ) (z : UnitTorus) (R : ℝ)
    (E : Fin n → Set UnitTorus)
    (hE : ∀ i, Metric.closedBall z (R + screeningScheduleCentreReach q i) ⊆ E i)
    (hInitial : ∀ x ∈ Metric.closedBall z (R + screeningScheduleInputReach q),
      U.value (p.1,x) = V.value (p',x)) :
    ∀ x ∈ Metric.closedBall z R,
      (physicalScreeningOnProduct m hm U q).value (p,x) =
        (physicalScreeningOnProduct m hm V q).value
          ((p',fun i ↦ restrictCandidates (E i ×ˢ univ) (p.2 i)),x) := by
  apply physicalScreeningPath_ofFn_eq_on_ball m hm _ _ _ _ _ _ z R
  · intro i
    rfl
  · intro i
    exact (restrictCandidates_of_subset
      (show screeningCentreRegion z (R + screeningScheduleCentreReach q i) ⊆
        E i ×ˢ (univ : Set ℝ) from fun y hy ↦ ⟨hE i hy,mem_univ _⟩) (p.2 i)).symm
  · exact hInitial

end FixedMass
