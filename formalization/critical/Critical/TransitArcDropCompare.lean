import Critical.TransitArcDropMedia

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcDropCompareInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 210000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}


open Trajectory.Body.Link LinearFlow LinearFlow.GridLine Secant Coordinates
variable {A R l r κ C T D₀ δ θ ξ M₀ : ℝ} {p z p' z' : Record.Box}
  {v : Gauge W φ m B (scale j)} {v' : Gauge W φ m.half B (scale (j+1))}
  {c : ℝ → ℝ} {k i : ℕ}

variable {b : ℝ → State} {a L : Coordinates.Kinetic} {Hs σ : ℝ}
  {pulse₀ : (ℕ → Ω) → UnitTorusOperator}

local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "η₀" => constantMode (Seed.copy W 0)


namespace Room
variable {s} (h : s.Room (-N,x,0)) {n l : ℕ}


theorem desk_agree (hn : n < s.grid.k) (hn' : 1 ≤ (⌊N⌋₊:ℝ))
    {R : ℝ} (hh : m.cellRadius s.grid ⌊N⌋₊ n ≤ R/2)
    (u v : Tape n) {y : UnitTorus}
    (hv : ∀ t, ∀ z ∈ testing R y, (u t z).re = (v t z).re) :
    Real.sqrt (s.grid.t (n+1)) ≤ R/2 ∧
    ∀ l, l = n ∨ l = n+1 → ∀ f, Alarm.Inside f y (R/2) →
      (h.play n l).V u f = (h.play n l).V v f := by
  let w := Real.sqrt (s.grid.t (n+1))
  have hw : 0 < w := Real.sqrt_pos.mpr (s.grid.pos _)
  have he := s.rolling_good.2.1.1
  have h₀ : w ≤ m.cellRadius s.grid ⌊N⌋₊ n := by
    rw [cellRadius,add_mul,one_mul]
    exact le_add_of_nonneg_left (mul_nonneg (mul_pos m.dependency_pos he).le hw.le)
  have h₁ : m.cost s.grid ⌊N⌋₊ (n+1) ≤ m.cellRadius s.grid ⌊N⌋₊ n :=
    (m.cost_bound s.grid he n hn).trans (by
      rw [cellRadius,add_mul]
      exact le_add_of_nonneg_right (by positivity))
  have h₂ : m.cost s.grid ⌊N⌋₊ n ≤ m.cellRadius s.grid ⌊N⌋₊ n := by
    rw [m.cost_step] at h₁
    exact (le_add_of_nonneg_right (hw.le.trans (m.reach_large hn' hw))).trans h₁
  refine ⟨h₀.trans hh,?_⟩
  intro l hl
  have hl' : m.cost s.grid ⌊N⌋₊ l ≤ m.cellRadius s.grid ⌊N⌋₊ n := by
    rcases hl with h' | h' <;> subst l
    · exact h₂
    · exact h₁
  exact agreement h.data.i m s.grid B h.data.c h.data.kinetic h.symbol he n hn' l
    (x := y) (R := R/2) (u := u) (v := v) (fun t z hz => hv t z
      (Metric.closedBall_subset_closedBall
        (by linarith only [hh,hl'] : R/2+m.cost s.grid ⌊N⌋₊ l ≤ R) hz))

def jumpBound (q : Plan β) (κ : ℝ) :=
  4*q.setup.M*(stateCost (β/2) κ)^2

def jumpError (s : Gauge W φ m B N) (κ : ℝ) :=
  insertionError (β/2) κ (4*q.setup.M) (q.setup.potential/s.startTime)

theorem desk_entries (hn : n < s.grid.k) (hn' : 1 ≤ (⌊N⌋₊:ℝ))
    (hx : ‖kinetic x‖ ≤ β/1024) (ha : ‖a‖ ≤ β/1024)
    (hk : CrossDecay β κ) (hπ : 2*Real.pi*Real.sqrt (s.grid.t (n+1)) ≤ 1)
    {b f : ℝ → Modes.Sample (ℕ → Ω)}
    (hb : b r = s.gridPhase n x) (hf : f r = s.gridPhase (n+1) x) :
    let w := Real.sqrt (s.grid.t (n+1))
    let g := s.grid.tiles n
    ∃ F : Fin g.n → Tape n → ℝ, (∀ i z, Meter.Drop.tile g b f r (s.grid.t (n+1)) a i z =
        F i (m.restoredTape W φ h.data.i s.grid n z)) ∧
      (∀ i, Measurable (F i)) ∧ (∀ i u, |F i u| ≤ jumpBound q κ) ∧
      ∀ i R, m.cellRadius s.grid ⌊N⌋₊ n ≤ R/2 → ∀ u v : Tape n,
        (∀ l, ∀ z ∈ testing R (g.center i), (u l z).re = (v l z).re) →
        |F i u - F i v| ≤ jumpError s κ * Real.exp (-(κ/6)*(R/w)) := by
  intro w g
  have ha' : ‖a‖ ≤ 1/8 := ha.trans (by linarith only [q.short])
  have hw : 0 < w := Real.sqrt_pos.mpr (s.grid.pos _)
  have hw' : w^2 = s.grid.t (n+1) := Real.sq_sqrt (s.grid.pos _).le
  have hu : w ≤ 1 := Real.sqrt_le_one.mpr (s.grid.unit _ hn)
  obtain ⟨p,hp,hp',hpT⟩ := h.desk_media hn (Or.inr rfl) hx ha ha' hk hπ
  obtain ⟨e,he,he',heT⟩ := h.desk_media hn (Or.inl rfl) hx ha ha' hk hπ
  have hi (z i) := h.desk_impact hn hk.1 ha' z i (hp z) (he z) (hpT z) (heT z)
  refine ⟨fun i u => impact g i (p u) (e u),?_,?_,fun i u => (hi u i).bound,?_⟩
  · intro i z
    have h₁ : (f r).ref.D = (matrixKinetic h.data.G h.cube).D := by
      rw [hf]
      exact h.principal_gridPhase _
    have h₂ : (b r).ref.D = (matrixKinetic h.data.G h.cube).D := by
      rw [hb]
      exact h.principal_gridPhase _
    have h₃ := (hp _).trans (h.desk_post n z)
    have h₄ := (he _).trans (h.desk_pre n z)
    rw [← hf] at h₃
    rw [← hb] at h₄
    exact (congrArg (fun t => Meter.Drop.tile g b f r t a i z) hw'.symm).trans
      (Meter.Drop.tile_impact hw g i h₁ h₂ h₃ h₄)
  · intro i
    exact impact_measurable g i _ _ _ _ (h.desk_ref n (n+1)) (h.desk_ref n n) hp he
  intro i R hR u v hv
  obtain ⟨hr,hh⟩ := h.desk_agree hn hn' hR u v hv
  refine impact_comparison hw hu (half_pos q.beta) hk.1 g i (hi u i) (hi v i)
    (hpT u) (heT u) (hp' u) (hp' v) (he' u) (he' v) hr ?_ ?_
  · rw [hp,hp]
    exact hh _ (Or.inr rfl)
  · rw [he,he]
    exact hh _ (Or.inl rfl)

end Room
end Gauge
end Critical.Shield.Method.Vary
