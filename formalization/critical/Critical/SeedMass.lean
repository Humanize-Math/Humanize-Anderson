import Critical.ReadoutStep

/-! Uniform terminal mass bounds from the physical shooting interval.
The factor multiplying the inverse squared cutoff is independent of
the prescribed bounded range of displacements. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Filter Topology
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {q : Chart} {u : ℝ}

/-- The whole displaced family is eventually inside the original microscopic
mass interval. Its width still contains the bare variance. -/
theorem Continuation.mass_scaled (h : q.Continuation φ W u) :
    ∃ M : ℝ, 0 < M ∧ ∀ R : ℝ, 0 < R → ∀ᶠ i in Cutoff.approach u,
      ∀ b : ℝ, |b| ≤ R →
        |parameter (q.model φ W) i b - 1| < M*i.variance/i.ε^2 := by
  obtain ⟨box,history⟩ := h.shooting
  refine ⟨box.M,box.pos.2.1,?_⟩
  intro R _
  filter_upwards [history,box.initial,box.faces W,Plan.corridor box W R]
    with i hi hinit hface hc
  intro b hb
  let e := (hi hinit).some
  have hx := hc (q.plan i) e (e.ready hface).1 b hb
  rw [e.box] at hx
  let x := parameter (q.model φ W) i b
  change 1-box.offset i < x ∧ x < 1+box.offset i at hx
  change |x-1| < box.offset i
  exact abs_lt.mpr ⟨by linarith only [hx.1],by linarith only [hx.2]⟩

/-- Since the bare variance tends to zero, any fixed positive coefficient
eventually bounds the rescaled terminal displacement. -/
theorem Continuation.mass_below (h : q.Continuation φ W u) {L : ℝ} (hL : 0 < L)
    (R : ℝ) (hR : 0 < R) :
    ∀ᶠ i in Cutoff.approach u, ∀ b : ℝ, |b| ≤ R →
      |parameter (q.model φ W) i b - 1| ≤ L/i.ε^2 := by
  obtain ⟨M,_,hm⟩ := h.mass_scaled
  have ht := (Cutoff.variance_zero (u := u)).const_mul M
  rw [mul_zero] at ht
  filter_upwards [hm R hR,ht.eventually (ge_mem_nhds hL)] with i hi hu
  intro b hb
  exact (hi b hb).le.trans (div_le_div_of_nonneg_right hu (sq_nonneg _))

theorem Continuation.mass_one (h : q.Continuation φ W u) (R : ℝ) (hR : 0 < R) :
    ∀ᶠ i in Cutoff.approach u, ∀ b : ℝ, |b| ≤ R →
      |parameter (q.model φ W) i b - 1| ≤ 1/i.ε^2 :=
  h.mass_below zero_lt_one R hR

theorem Continuation.mass (h : q.Continuation φ W u) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ R : ℝ, 0 < R → ∀ᶠ i in Cutoff.approach u,
      ∀ b : ℝ, |b| ≤ R → |parameter (q.model φ W) i b - 1| ≤ L/i.ε^2 :=
  ⟨1,zero_le_one,h.mass_one⟩

end Critical.Trajectory.Chart

