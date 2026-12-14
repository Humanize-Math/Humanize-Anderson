import FixedMass.Invertibility
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Local stability of the finite screening decisions in the
counterterm parameter, as used in v9, §9.1. -/

open Filter Function MeasureTheory Set
open scoped Topology

noncomputable section
namespace FixedMass

private theorem activation_decision_eventually_eq {A : Type*} [TopologicalSpace A]
    {a : A} {threshold : A → ℝ} (h : ContinuousAt threshold a) {mark : ℝ}
    (hne : mark ≠ threshold a) :
    ∀ᶠ b in 𝓝 a, (mark ≤ threshold b ↔ mark ≤ threshold a) := by
  rcases lt_or_gt_of_ne hne with hm | hm
  · filter_upwards [h.eventually (eventually_gt_nhds hm)] with b hb
    exact iff_of_true hb.le hm.le
  · filter_upwards [h.eventually (eventually_lt_nhds hm)] with b hb
    exact iff_of_false (not_le_of_gt hb) (not_le_of_gt hm)

/-- Candidate centres and marks are frozen, and the previous
decisions are carried in the state. -/
def finiteScreeningState {S : Type*} {J : ℕ → Type*}
    (initial : S) (step : ∀ q, S → (J q → Prop) → S)
    (threshold : ∀ q, ℝ → S → J q → ℝ) (mark : ∀ q, J q → ℝ)
    (c : ℝ) : ℕ → S
  | 0 => initial
  | q + 1 =>
    let s := finiteScreeningState initial step threshold mark c q
    step q s (fun j ↦ mark q j ≤ threshold q c s j)

theorem finiteScreeningState_eventually_eq {S : Type*} {J : ℕ → Type*} [∀ q, Fintype (J q)]
    (initial : S) (step : ∀ q, S → (J q → Prop) → S)
    (threshold : ∀ q, ℝ → S → J q → ℝ) (mark : ∀ q, J q → ℝ)
    (c : ℝ) (n : ℕ)
    (hThreshold : ∀ q < n, ∀ s j, ContinuousAt (fun d ↦ threshold q d s j) c)
    (hMarks : ∀ q < n, ∀ j,
      mark q j ≠ threshold q c (finiteScreeningState initial step threshold mark c q) j) :
    ∀ᶠ d in 𝓝 c, finiteScreeningState initial step threshold mark d n =
      finiteScreeningState initial step threshold mark c n := by
  induction n with
  | zero => exact Eventually.of_forall (fun _ ↦ rfl)
  | succ q ih =>
    let s := finiteScreeningState initial step threshold mark c q
    have hPrev := ih (fun i hi ↦ hThreshold i (Nat.lt_succ_of_lt hi))
      (fun i hi ↦ hMarks i (Nat.lt_succ_of_lt hi))
    have hEach (j : J q) :
        ∀ᶠ d in 𝓝 c, (mark q j ≤ threshold q d s j ↔ mark q j ≤ threshold q c s j) :=
      activation_decision_eventually_eq (hThreshold q (Nat.lt_succ_self q) s j)
        (hMarks q (Nat.lt_succ_self q) j)
    have hJoint := (eventually_all_finite (finite_univ : (univ : Set (J q)).Finite)).2
      (fun j _ ↦ hEach j)
    filter_upwards [hPrev, hJoint] with d hd hDecision
    simp only [finiteScreeningState, hd]
    apply congrArg (step q s)
    funext j
    exact propext (hDecision j (mem_univ j))

/-- An independent atomless mark avoids the threshold determined by
the previous state and the position of its candidate centre. -/
theorem ae_mark_ne_threshold {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {p : Measure Ω} {state : Ω → X} {mark : Ω → ℝ} {ν : Measure ℝ}
    [SFinite ν] [NoAtoms ν] (hState : Measurable state) (hMark : Measurable mark)
    (hJoint : p.map (fun ω ↦ (state ω, mark ω)) = (p.map state).prod ν)
    {threshold : X → ℝ} (hThreshold : Measurable threshold) :
    ∀ᵐ ω ∂p, mark ω ≠ threshold (state ω) := by
  let bad : Set (X × ℝ) := {w | w.2 = threshold w.1}
  have hBad : MeasurableSet bad := measurableSet_eq_fun measurable_snd
    (hThreshold.comp measurable_fst)
  have hSections : ∀ᵐ x ∂p.map state, ∃ poles : Set ℝ, poles.Countable ∧
      ∀ z, (x, z) ∈ bad → z ∈ poles :=
    Eventually.of_forall (fun x ↦ ⟨{threshold x}, countable_singleton _, fun _ h ↦ h⟩)
  have hAE : ∀ᵐ w ∂p.map (fun ω ↦ (state ω, mark ω)), w ∉ bad := by
    rw [hJoint]
    exact ae_avoid_countable_sections hBad hSections
  exact ae_of_ae_map (hState.prodMk hMark).aemeasurable hAE

/-- Local constancy of the decisions and a deterministic bound give
continuity of the expected flow in counterterm and time. -/
theorem continuousAt_screened_expectation {Ω S : Type*} [MeasurableSpace Ω]
    {p : Measure Ω} [IsFiniteMeasure p] (x : ℝ × ℝ) (F : ℝ × ℝ → S → Ω → ℝ)
    (state : ℝ → Ω → S) {B : ℝ}
    (hState : ∀ᵐ ω ∂p, ∀ᶠ c in 𝓝 x.1, state c ω = state x.1 ω)
    (hCont : ∀ᵐ ω ∂p, ContinuousAt (fun y ↦ F y (state x.1 ω) ω) x)
    (hMeas : ∀ y, Measurable (fun ω ↦ F y (state y.1 ω) ω))
    (hBound : ∀ᶠ y in 𝓝 x, ∀ᵐ ω ∂p, ‖F y (state y.1 ω) ω‖ ≤ B) :
    ContinuousAt (fun y ↦ ∫ ω, F y (state y.1 ω) ω ∂p) x := by
  apply tendsto_integral_filter_of_dominated_convergence (fun _ ↦ B)
    (Eventually.of_forall (fun y ↦ (hMeas y).aestronglyMeasurable)) hBound (integrable_const B)
  filter_upwards [hState, hCont] with ω hs hc
  apply hc.tendsto.congr'
  exact ((continuous_fst.tendsto x).eventually hs).mono
    (fun y hy ↦ congrArg (fun s ↦ F y s ω) hy.symm)

end FixedMass
