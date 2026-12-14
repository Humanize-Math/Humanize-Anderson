import FixedMass.PoissonCandidateRestriction
import FixedMass.ScreeningPathLaw

/-! Exact spatial dependence of the physical screening update.
The nonlocal free correction is deterministic and unchanged between
the two tests. -/

open Function MeasureTheory PAM4D Set
open scoped BigOperators ContDiff ContinuousMap ENNReal FixedMass InnerProductSpace

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]

private theorem multiplication_eq_on_supported_smooth
    (U : ScreeningPotentialSection Ω) (V : ScreeningPotentialSection Ξ) (sample : Ω) (ξ : Ξ)
    {E : Set UnitTorus} (hAgree : ∀ x ∈ E, U.value (sample,x) = V.value (ξ,x))
    (F : C(UnitTorus, ℂ)) (hF : tsupport (F : UnitTorus → ℂ) ⊆ E) :
    U.operator sample (torusInitialDataL2 F) = V.operator ξ (torusInitialDataL2 F) := by
  apply Lp.ext
  filter_upwards [U.operator_coe sample (torusInitialDataL2 F),
    V.operator_coe ξ (torusInitialDataL2 F),
    ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) (volume : Measure UnitTorus) F]
    with x h₁ h₂ h₃
  rw [h₁, h₂]
  by_cases hx : x ∈ E
  · rw [hAgree x hx]
  · have hZero : F x = 0 := by
      by_contra hn
      exact hx (hF (subset_closure (show x ∈ Function.support (F : UnitTorus → ℂ) from hn)))
    change (torusInitialDataL2 F) x = F x at h₃
    rw [h₃, hZero, mul_zero, mul_zero]

/-- Agreement on the Dirichlet region suffices for equality of the
actual Rayleigh infimum, including the case of an empty test class. -/
theorem unitTorusLocalEnergy_eq_of_agree
    (m τ : ℝ) (hm : 0 < m) (hτ : 0 < τ)
    (U : ScreeningPotentialSection Ω) (V : ScreeningPotentialSection Ξ) (sample : Ω) (ξ : Ξ)
    {E : Set UnitTorus} (hAgree : ∀ x ∈ E, U.value (sample,x) = V.value (ξ,x)) :
    unitTorusLocalEnergy m τ hm hτ (U.operator sample) E =
      unitTorusLocalEnergy m τ hm hτ (V.operator ξ) E := by
  have hClosed : IsClosed {p : UnitTorusH1Ambient |
      graphScreenedEnergy m τ hm hτ (U.operator sample) p =
        graphScreenedEnergy m τ hm hτ (V.operator ξ) p} :=
    isClosed_eq (continuous_graphScreenedEnergy m τ hm hτ _)
      (continuous_graphScreenedEnergy m τ hm hτ _)
  have hAgreeSmooth :
      {p | ∃ (F : C(UnitTorus, ℂ)) (hF : ContDiff ℝ ∞ (fun x ↦ F (torusProjection4 1 x))),
          tsupport (F : UnitTorus → ℂ) ⊆ E ∧ p = unitTorusSmoothGraph F hF} ⊆
        {p : UnitTorusH1Ambient | graphScreenedEnergy m τ hm hτ (U.operator sample) p =
          graphScreenedEnergy m τ hm hτ (V.operator ξ) p} := by
    rintro _ ⟨F, hF, hs, rfl⟩
    change graphScreenedEnergy m τ hm hτ (U.operator sample) (unitTorusSmoothGraph F hF) =
      graphScreenedEnergy m τ hm hτ (V.operator ξ) (unitTorusSmoothGraph F hF)
    simp only [graphScreenedEnergy, ContinuousLinearMap.sub_apply, unitTorusSmoothGraph]
    rw [multiplication_eq_on_supported_smooth U V sample ξ hAgree F hs]
  unfold unitTorusLocalEnergy
  congr 1
  funext p
  have hp := closure_minimal hAgreeSmooth hClosed p.2.1
  exact congrArg (τ * ·) hp

theorem screeningEnergy_eq_of_agree (m : ℝ) (hm : 0 < m) (q : ScreeningRadius)
    (U : ScreeningPotentialSection Ω) (V : ScreeningPotentialSection Ξ) (sample : Ω) (ξ : Ξ)
    (y : UnitTorus)
    (hAgree : ∀ x ∈ Metric.closedBall y (q.width / 2), U.value (sample,x) = V.value (ξ,x)) :
    screeningEnergy m hm q U sample y = screeningEnergy m hm q V ξ y :=
  unitTorusLocalEnergy_eq_of_agree m _ hm (pow_pos q.radius_pos 2) U V sample ξ hAgree

/-- Centres capable of changing the update at a point have distance
at most twice the nonnegative part of the testing width. -/
def ScreeningRadius.centreReach (q : ScreeningRadius) : ℝ :=
  2 * max 0 q.width

/-- Each such centre reads the pre-update potential on a test ball
of radius half the testing width. -/
def ScreeningRadius.inputReach (q : ScreeningRadius) : ℝ :=
  (5 / 2) * max 0 q.width

theorem ScreeningRadius.centreReach_nonneg (q : ScreeningRadius) : 0 ≤ q.centreReach :=
  mul_nonneg (by norm_num) (le_max_left _ _)

theorem ScreeningRadius.centreReach_le_inputReach (q : ScreeningRadius) :
    q.centreReach ≤ q.inputReach :=
  mul_le_mul_of_nonneg_right (by norm_num) (le_max_left _ _)

def screeningCentreRegion (z : UnitTorus) (R : ℝ) : Set (UnitTorus × ℝ) :=
  Prod.fst ⁻¹' Metric.closedBall z R

theorem measurableSet_screeningCentreRegion (z : UnitTorus) (R : ℝ) :
    MeasurableSet (screeningCentreRegion z R) :=
  Metric.isClosed_closedBall.measurableSet.preimage measurable_fst

private theorem dist_le_add_radius {z x y : UnitTorus} {R W : ℝ}
    (hx : x ∈ Metric.closedBall z R) (hy : dist x y ≤ W) :
    y ∈ Metric.closedBall z (R + W) := by
  rw [Metric.mem_closedBall] at hx ⊢
  calc
    dist y z ≤ dist y x + dist x z := dist_triangle _ _ _
    _ ≤ W + R := add_le_add (by simpa only [dist_comm y x] using hy) hx
    _ = _ := add_comm _ _

private theorem dist_width_le_centreReach (q : ScreeningRadius) :
    2 * q.width ≤ q.centreReach :=
  mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)

private theorem dist_clearance_le_centreReach (q : ScreeningRadius) :
    q.width / 8 ≤ q.centreReach := by
  unfold ScreeningRadius.centreReach
  have h₀ : 0 ≤ max 0 q.width := le_max_left _ _
  have h₁ : q.width ≤ max 0 q.width := le_max_right _ _
  linarith

private theorem centreReach_add_half_le_inputReach (q : ScreeningRadius) :
    q.centreReach + q.width / 2 ≤ q.inputReach := by
  unfold ScreeningRadius.centreReach ScreeningRadius.inputReach
  have h : q.width ≤ max 0 q.width := le_max_right _ _
  linarith

private theorem testBall_subset_of_centre (z y : UnitTorus) (R : ℝ) (q : ScreeningRadius)
    (hy : y ∈ Metric.closedBall z (R + q.centreReach)) :
    Metric.closedBall y (q.width / 2) ⊆ Metric.closedBall z (R + q.inputReach) := by
  intro v hv
  rw [Metric.mem_closedBall] at hy hv ⊢
  have h := dist_triangle v y z
  linarith [centreReach_add_half_le_inputReach q]

private theorem screeningRegion_iff_marked_exists
    (q : ScreeningRadius) (w : UnitTorusCandidate) (energy : UnitTorus → ℝ) (x : UnitTorus) :
    x ∈ screeningRegion q.width q.delta
        (fun j => (w.2 j).1) (fun j => (w.2 j).2) energy ↔
      (∃ i, (w.2 i).2 ≤ activationProbability q.delta (energy (w.2 i).1) ∧
        dist x (w.2 i).1 ≤ 2 * q.width) ∨
      ¬∃ i, dist x (w.2 i).1 ≤ q.width / 8 := by
  simp only [screeningRegion, mem_setOf_eq, not_exists, not_le]

private theorem screeningRegion_restrict_on_ball
    (q : ScreeningRadius) (w : UnitTorusCandidate) (energy : UnitTorus → ℝ)
    {z x : UnitTorus} {R : ℝ} (hx : x ∈ Metric.closedBall z R) :
    let c := restrictCandidates (screeningCentreRegion z (R + q.centreReach)) w
    x ∈ screeningRegion q.width q.delta
        (fun j => (c.2 j).1) (fun j => (c.2 j).2) energy ↔
      x ∈ screeningRegion q.width q.delta
        (fun j => (w.2 j).1) (fun j => (w.2 j).2) energy := by
  dsimp only
  rw [screeningRegion_iff_marked_exists, screeningRegion_iff_marked_exists,
    exists_restrictCandidates_iff _ w (fun p : UnitTorus × ℝ =>
      p.2 ≤ activationProbability q.delta (energy p.1) ∧ dist x p.1 ≤ 2 * q.width),
    exists_restrictCandidates_iff _ w (fun p : UnitTorus × ℝ => dist x p.1 ≤ q.width / 8)]
  constructor
  · rintro (⟨i, _, hi⟩ | hClear)
    · exact Or.inl ⟨i, hi⟩
    · right
      rintro ⟨i, hi⟩
      exact hClear ⟨i, dist_le_add_radius hx (hi.trans (dist_clearance_le_centreReach q)), hi⟩
  · rintro (⟨i, hi⟩ | hClear)
    · exact Or.inl ⟨i, dist_le_add_radius hx (hi.2.trans (dist_width_le_centreReach q)), hi⟩
    · exact Or.inr fun ⟨i, _, hi⟩ ↦ hClear ⟨i, hi⟩

/-- To update the potential in a closed ball, it is enough to know
the old potential out to the test radius and the marked candidates
out to the smaller centre radius. -/
theorem physicalScreeningIncrement_eq_on_ball_of_sameEntries
    (m : ℝ) (hm : 0 < m) (q : ScreeningRadius)
    (U : ScreeningPotentialSection Ω) (V : ScreeningPotentialSection Ξ)
    (c : Ω → UnitTorusCandidate) (d : Ξ → UnitTorusCandidate)
    (sample : Ω) (ξ : Ξ) (z : UnitTorus) (R : ℝ)
    (hAgree : ∀ y ∈ Metric.closedBall z (R + q.inputReach), U.value (sample,y) = V.value (ξ,y))
    (hCandidates : (restrictCandidates (screeningCentreRegion z (R + q.centreReach)) (c sample)).sameEntries
      (restrictCandidates (screeningCentreRegion z (R + q.centreReach)) (d ξ)))
    {x : UnitTorus} (hx : x ∈ Metric.closedBall z R) :
    physicalScreeningIncrement m hm q U c (sample,x) =
      physicalScreeningIncrement m hm q V d (ξ,x) := by
  classical
  let E := screeningCentreRegion z (R + q.centreReach)
  let a := restrictCandidates E (c sample)
  let b := restrictCandidates E (d ξ)
  let e := screeningEnergy m hm q U sample
  let f := screeningEnergy m hm q V ξ
  have ha (j : Fin a.1) : (a.2 j).1 ∈ Metric.closedBall z (R + q.centreReach) := by
    obtain ⟨i, hi, he⟩ := (exists_restrictCandidates_iff E (c sample) (· = a.2 j)).mp ⟨j,rfl⟩
    exact he ▸ hi
  have he (j : Fin a.1) : e (a.2 j).1 = f (a.2 j).1 :=
    screeningEnergy_eq_of_agree m hm q U V sample ξ (a.2 j).1
      (fun y hy ↦ hAgree y (testBall_subset_of_centre z (a.2 j).1 R q (ha j) hy))
  have hMem :
      x ∈ screeningRegion q.width q.delta (fun j => (a.2 j).1) (fun j => (a.2 j).2) e ↔
      x ∈ screeningRegion q.width q.delta (fun j => (a.2 j).1) (fun j => (a.2 j).2) f := by
    simp only [screeningRegion, mem_setOf_eq, he]
  have hEntries :
      x ∈ screeningRegion q.width q.delta (fun j => (a.2 j).1) (fun j => (a.2 j).2) f ↔
      x ∈ screeningRegion q.width q.delta (fun j => (b.2 j).1) (fun j => (b.2 j).2) f := by
    rw [screeningRegion_iff_marked_exists, screeningRegion_iff_marked_exists]
    exact or_congr (hCandidates fun p ↦
      p.2 ≤ activationProbability q.delta (f p.1) ∧ dist x p.1 ≤ 2 * q.width)
      ((hCandidates fun p ↦ dist x p.1 ≤ q.width / 8).not)
  unfold physicalScreeningIncrement addScreeningPotential
  apply if_congr _ rfl rfl
  change (x ∈ screeningRegion q.width q.delta _ _ e) ↔
    (x ∈ screeningRegion q.width q.delta _ _ f)
  have hc := screeningRegion_restrict_on_ball q (c sample) e hx
  have hd := screeningRegion_restrict_on_ball q (d ξ) f hx
  exact hc.symm.trans (hMem.trans (hEntries.trans hd))

theorem physicalScreeningIncrement_eq_on_ball
    (m : ℝ) (hm : 0 < m) (q : ScreeningRadius)
    (U : ScreeningPotentialSection Ω) (V : ScreeningPotentialSection Ξ)
    (c : Ω → UnitTorusCandidate) (d : Ξ → UnitTorusCandidate)
    (sample : Ω) (ξ : Ξ) (z : UnitTorus) (R : ℝ)
    (hAgree : ∀ y ∈ Metric.closedBall z (R + q.inputReach), U.value (sample,y) = V.value (ξ,y))
    (hCandidates : restrictCandidates (screeningCentreRegion z (R + q.centreReach)) (c sample) =
      restrictCandidates (screeningCentreRegion z (R + q.centreReach)) (d ξ))
    {x : UnitTorus} (hx : x ∈ Metric.closedBall z R) :
    physicalScreeningIncrement m hm q U c (sample,x) = physicalScreeningIncrement m hm q V d (ξ,x) :=
  physicalScreeningIncrement_eq_on_ball_of_sameEntries m hm q U V c d sample ξ z R hAgree
    (by rw [hCandidates]; exact fun _ ↦ Iff.rfl) hx

/-- The reach of successive synchronous updates is additive. -/
def screeningPathInputReach (ss : List (ScreeningStep Ω)) : ℝ :=
  (ss.map fun s => s.radius.inputReach).sum

theorem ScreeningRadius.inputReach_nonneg (q : ScreeningRadius) : 0 ≤ q.inputReach :=
  q.centreReach_nonneg.trans q.centreReach_le_inputReach

@[simp] theorem screeningPathInputReach_nil : screeningPathInputReach ([] : List (ScreeningStep Ω)) = 0 :=
  rfl

@[simp] theorem screeningPathInputReach_cons (s : ScreeningStep Ω) (ss : List (ScreeningStep Ω)) :
    screeningPathInputReach (s :: ss) = s.radius.inputReach + screeningPathInputReach ss :=
  rfl

private theorem restrict_eq_of_subset {A B : Set (UnitTorus × ℝ)} (hBA : B ⊆ A)
    {x y : UnitTorusCandidate} (h : restrictCandidates A x = restrictCandidates A y) :
    restrictCandidates B x = restrictCandidates B y := by
  rw [← restrictCandidates_of_subset hBA x, ← restrictCandidates_of_subset hBA y, h]

/-- Two realized screening paths agree in the output ball when
their initial potentials agree on the backward enlargement and
their marked candidate restrictions agree at every radius. -/
theorem physicalScreeningPath_eq_on_ball
    (m : ℝ) (hm : 0 < m) (U : ScreeningPotentialSection Ω) (V : ScreeningPotentialSection Ξ)
    (ss : List (ScreeningStep Ω)) (tt : List (ScreeningStep Ξ))
    (sample : Ω) (reference : Ξ) (z : UnitTorus) (R M : ℝ)
    (hSteps : List.Forall₂ (fun (s : ScreeningStep Ω) (t : ScreeningStep Ξ) =>
      s.radius = t.radius ∧
      restrictCandidates (screeningCentreRegion z M) (s.candidates sample) =
        restrictCandidates (screeningCentreRegion z M) (t.candidates reference)) ss tt)
    (hReach : R + screeningPathInputReach ss ≤ M)
    (hInitial : ∀ y ∈ Metric.closedBall z (R + screeningPathInputReach ss),
      U.value (sample,y) = V.value (reference,y)) :
    ∀ x ∈ Metric.closedBall z R,
      (physicalScreeningPath m hm U ss).value (sample,x) =
        (physicalScreeningPath m hm V tt).value (reference,x) := by
  induction hSteps generalizing U V with
  | nil =>
    intro x hx
    exact hInitial x (by simpa only [screeningPathInputReach_nil, add_zero] using hx)
  | @cons s t ss tt hStep hTail ih =>
    obtain ⟨hRadius, hCandidates⟩ := hStep
    let R' := R + screeningPathInputReach ss
    have hRad : R' + s.radius.inputReach = R + screeningPathInputReach (s :: ss) := by
      rw [screeningPathInputReach_cons]
      dsimp [R']
      ring
    have hReach' : R + screeningPathInputReach ss ≤ M := by
      change R' ≤ M
      linarith [s.radius.inputReach_nonneg]
    have hSub : screeningCentreRegion z (R' + s.radius.centreReach) ⊆ screeningCentreRegion z M :=
      preimage_mono (Metric.closedBall_subset_closedBall (by
        linarith [s.radius.centreReach_le_inputReach]))
    have hCandidates' := restrict_eq_of_subset hSub hCandidates
    have hOld (y : UnitTorus) (hy : y ∈ Metric.closedBall z (R' + s.radius.inputReach)) :
        U.value (sample,y) = V.value (reference,y) :=
      hInitial y (hRad ▸ hy)
    have hNew (y : UnitTorus) (hy : y ∈ Metric.closedBall z R') :
        (U.advance m hm s.radius s.candidates s.measurable_candidates).value (sample,y) =
          (V.advance m hm t.radius t.candidates t.measurable_candidates).value (reference,y) := by
      have h := physicalScreeningIncrement_eq_on_ball m hm s.radius U V s.candidates t.candidates
        sample reference z R' hOld hCandidates' hy
      change U.value (sample,y) - physicalScreeningIncrement m hm s.radius U s.candidates (sample,y) =
        V.value (reference,y) - physicalScreeningIncrement m hm t.radius V t.candidates (reference,y)
      rw [← hRadius, ← h, hOld y (Metric.closedBall_subset_closedBall
        (by linarith [s.radius.inputReach_nonneg]) hy)]
    exact ih _ _ hReach' hNew

/-- The pointwise initial input and the finite candidate lists can
both be cut to the same enlarged ball for a local observation. -/
def ScreeningPotentialSection.zeroOutside (U : ScreeningPotentialSection Ω) (E : Set UnitTorus)
    (hE : MeasurableSet E) : ScreeningPotentialSection Ω where
  value := (Prod.snd ⁻¹' E).indicator U.value
  measurable_value := U.measurable_value.indicator (hE.preimage measurable_snd)
  bound := U.bound
  bound_nonneg := U.bound_nonneg
  abs_le_bound p := by
    by_cases h : p.2 ∈ E
    · rw [indicator_of_mem (show p ∈ Prod.snd ⁻¹' E from h)]
      exact U.abs_le_bound p
    · rw [indicator_of_not_mem (show p ∉ Prod.snd ⁻¹' E from h), abs_zero]
      exact U.bound_nonneg

def ScreeningStep.restrictCentres (s : ScreeningStep Ω) (z : UnitTorus) (R : ℝ) : ScreeningStep Ω where
  radius := s.radius
  candidates := restrictCandidates (screeningCentreRegion z R) ∘ s.candidates
  measurable_candidates := by
    exact (measurable_restrictCandidates (measurableSet_screeningCentreRegion z R)).comp
      s.measurable_candidates

theorem physicalScreeningPath_localState
    (m : ℝ) (hm : 0 < m) (U : ScreeningPotentialSection Ω) (ss : List (ScreeningStep Ω))
    (sample : Ω) (z : UnitTorus) (R M : ℝ) (hReach : R + screeningPathInputReach ss ≤ M)
    {x : UnitTorus} (hx : x ∈ Metric.closedBall z R) :
    (physicalScreeningPath m hm U ss).value (sample,x) =
      (physicalScreeningPath m hm (U.zeroOutside (Metric.closedBall z M)
        Metric.isClosed_closedBall.measurableSet) (ss.map fun s => s.restrictCentres z M)).value
          (sample,x) := by
  apply physicalScreeningPath_eq_on_ball (M := M) (z := z) (R := R)
  · clear hReach hx
    induction ss with
    | nil => exact List.Forall₂.nil
    | cons s ss ih =>
      exact List.Forall₂.cons ⟨rfl, (restrictCandidates_of_subset (subset_refl _)
        (s.candidates sample)).symm⟩ ih
  · exact hReach
  · intro y hy
    have hy' := Metric.closedBall_subset_closedBall hReach hy
    change U.value (sample,y) = (Prod.snd ⁻¹' Metric.closedBall z M).indicator U.value (sample,y)
    rw [indicator_of_mem (show (sample,y) ∈ Prod.snd ⁻¹' Metric.closedBall z M from hy')]
  · exact hx

/-- Input reach of the actual finite sequence of screening radii. -/
def screeningScheduleInputReach {n : ℕ} (q : Fin n → ScreeningRadius) : ℝ :=
  ∑ i, (q i).inputReach

private theorem screeningPathInputReach_ofFn {n : ℕ} (s : Fin n → ScreeningStep Ω) :
    screeningPathInputReach (List.ofFn s) = ∑ i, (s i).radius.inputReach := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, screeningPathInputReach_cons, Fin.sum_univ_succ]
    exact congrArg ((s 0).radius.inputReach + ·) (ih (fun i ↦ s i.succ))

/-- Restrict every candidate draw of the schedule to one spatial ball. -/
def restrictScreeningSamples {n : ℕ} (z : UnitTorus) (M : ℝ)
    (p : Ω × (Fin n → UnitTorusCandidate)) : Ω × (Fin n → UnitTorusCandidate) :=
  (p.1, fun i ↦ restrictCandidates (screeningCentreRegion z M) (p.2 i))

theorem measurable_restrictScreeningSamples {n : ℕ} (z : UnitTorus) (M : ℝ) :
    Measurable (restrictScreeningSamples (Ω := Ω) (n := n) z M) :=
  measurable_fst.prodMk (measurable_pi_lambda _ fun i =>
    (measurable_restrictCandidates (measurableSet_screeningCentreRegion z M)).comp
      ((measurable_pi_apply i).comp measurable_snd))

/-- The actual screened potential in the output ball is exactly the
same when evaluated with truncated initial data and only the
regional restrictions of all marked Poisson draws. -/
theorem physicalScreeningOnProduct_localState {n : ℕ} (m : ℝ) (hm : 0 < m)
    (U : ScreeningPotentialSection Ω) (q : Fin n → ScreeningRadius)
    (p : Ω × (Fin n → UnitTorusCandidate)) (z : UnitTorus) (R M : ℝ)
    (hReach : R + screeningScheduleInputReach q ≤ M)
    {x : UnitTorus} (hx : x ∈ Metric.closedBall z R) :
    (physicalScreeningOnProduct m hm U q).value (p,x) =
      (physicalScreeningOnProduct m hm
        (U.zeroOutside (Metric.closedBall z M) Metric.isClosed_closedBall.measurableSet) q).value
          (restrictScreeningSamples z M p,x) := by
  let U₀ := U.reindex (Prod.fst : Ω × (Fin n → UnitTorusCandidate) → Ω) measurable_fst
  let S : List (ScreeningStep (Ω × (Fin n → UnitTorusCandidate))) := List.ofFn fun i =>
    { radius := q i
      candidates := fun s => s.2 i
      measurable_candidates := (measurable_pi_apply i).comp measurable_snd }
  have h₀ : physicalScreeningOnProduct m hm U q = physicalScreeningPath m hm U₀ S := rfl
  have hReach' : R + screeningPathInputReach S ≤ M := by
    dsimp only [S]
    rw [screeningPathInputReach_ofFn]
    exact hReach
  have h := physicalScreeningPath_localState m hm U₀ S p z R M hReach' hx
  let U' := U.zeroOutside (Metric.closedBall z M) Metric.isClosed_closedBall.measurableSet
  have h₁ :
      (physicalScreeningOnProduct m hm U' q).reindex
        (restrictScreeningSamples z M) (measurable_restrictScreeningSamples z M) =
        physicalScreeningPath m hm
          (U₀.zeroOutside (Metric.closedBall z M) Metric.isClosed_closedBall.measurableSet)
          (S.map fun s => s.restrictCentres z M) := by
    unfold physicalScreeningOnProduct
    rw [← physicalScreeningPath_reindex]
    simp only [S, List.map_ofFn]
    rfl
  rw [h₀, h]
  exact congrArg (fun V : ScreeningPotentialSection (Ω × (Fin n → UnitTorusCandidate)) ↦
    V.value (p,x)) h₁.symm

/-- The geometric schedule adds at most a fixed multiple of its
final radius to the exact spatial region of dependence. -/
theorem geometricScreeningSteps_inputReach_le {r₀ a rFinal : ℝ}
    (hr : 0 < r₀) (ha : 1 < a) (hFinal : r₀ ≤ rFinal) {B : ℝ} (hB : 0 ≤ B) (δ : ℝ) :
    screeningScheduleInputReach (geometricScreeningSteps hr ha (rFinal := rFinal) B δ) ≤
      (5 / 2) * B * (a / (a - 1)) * rFinal := by
  let N := screeningCount r₀ a rFinal
  have ha₀ : 0 < a := zero_lt_one.trans ha
  have hLast : screeningRadius r₀ a N ≤ rFinal := (screeningCount_brackets hr ha hFinal).1
  have hBound : (∑ i ∈ Finset.range N, screeningRadius r₀ a (i + 1)) ≤
      (a / (a - 1)) * rFinal := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr ha)]
    linarith [sum_screeningRadius_succ_mul (r₀ := r₀) (a := a) N,
      mul_le_mul_of_nonneg_left hLast ha₀.le, mul_nonneg ha₀.le hr.le]
  have hFact :
      screeningScheduleInputReach (geometricScreeningSteps hr ha (rFinal := rFinal) B δ) =
        ((5 / 2) * B) * ∑ i ∈ Finset.range N, screeningRadius r₀ a (i + 1) := by
    calc
      _ = ∑ i : Fin N, ((5 / 2) * B) * screeningRadius r₀ a (i.1 + 1) := by
        unfold screeningScheduleInputReach
        apply Finset.sum_congr rfl
        intro i hi
        simp only [geometricScreeningSteps, ScreeningRadius.inputReach]
        rw [max_eq_right (mul_nonneg hB (screeningRadius_pos hr ha₀ _).le)]
        ring
      _ = _ := by
        rw [← Finset.mul_sum]
        exact congrArg (((5 / 2) * B) * ·)
          (Fin.sum_univ_eq_sum_range (fun i => screeningRadius r₀ a (i + 1)) N)
  rw [hFact, show 5 / 2 * B * (a / (a - 1)) * rFinal =
    ((5 / 2) * B) * ((a / (a - 1)) * rFinal) by ring]
  exact mul_le_mul_of_nonneg_left hBound (show 0 ≤ (5 / 2) * B by positivity)

end FixedMass
