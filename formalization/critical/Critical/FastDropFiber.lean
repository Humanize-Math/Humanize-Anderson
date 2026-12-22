import Critical.FastDropSpread

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance fastDropFiberInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 670000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace GridDrop
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}


open Trajectory.Body.Link LinearFlow LinearFlow.GridLine Secant Coordinates
variable {A R l r κ C T D₀ δ θ ξ M₀ : ℝ} {p z p' z' : Record.Box}

  {c : ℝ → ℝ} {k i : ℕ}

variable {b : ℝ → State} {a L : Coordinates.Kinetic} {Hs σ : ℝ}
  {pulse₀ : (ℕ → Ω) → UnitTorusOperator}

local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "η₀" => constantMode (Seed.copy W 0)

open Meter.Drop

variable {ρ : ℝ} {cells : Cover ρ} {ι : Cutoff} {n : ℕ} {τ : ℝ}
  {grid : Mesh q.setup N τ}

variable {d : Budget ρ} {X : Fin cells.n → (ℕ → Ω) → ℝ}

/-- The approximation is measured in mean square and may depend on the
physical direction. It need not agree with the exact field on every tape. -/
structure Fiber (d : Budget ρ) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (ι : Cutoff) (grid : Mesh q.setup N τ)
    (n : ℕ) (cells : Cover ρ) (X : Fin cells.n → (ℕ → Ω) → ℝ) : Prop where
  layer : n < grid.k
  pad : 8*m.padding φ ι grid n ≤ d.H*ρ
  positive : 0 < d.K
  fee : 0 < d.E
  meas : ∀ i, Measurable (X i)
  bound : ∀ i z, |X i z| ≤ d.K
  fourth : ∀ i, (∫ z, (X i z)^4 ∂law₀) ≤ d.U
  approx : ∀ i R, d.H*ρ/8 ≤ R → ∃ Y : Tape n → ℝ, Measurable Y ∧
    (∀ u v : Tape n, (∀ l, ∀ x ∈ testing R (cells.center i), (u l x).re = (v l x).re) →
      Y u = Y v) ∧
    (∫ z, (Y (m.restoredTape W φ ι grid n z))^2 ∂law₀) ≤ d.K^2 ∧
    MemLp (Y ∘ m.restoredTape W φ ι grid n) 2 law₀ ∧
    (∫ z, (X i z - Y (m.restoredTape W φ ι grid n z))^2 ∂law₀) ≤
      (d.E * Real.exp (-d.κ*(R/ρ)))^2

theorem Fiber.remote (h : Fiber d W φ m ι grid n cells X) : Remote d cells law₀ X := by
  refine ⟨h.positive,h.fee,h.meas,h.bound,h.fourth,?_⟩
  intro i j hij
  let a := cells.center i
  let b := cells.center j
  let R := dist a b / 8
  have hr : d.H*ρ/8 ≤ R := div_le_div_of_nonneg_right hij (by norm_num)
  obtain ⟨U,hu,h₁,hb,hm,he⟩ := h.approx i R hr
  obtain ⟨V,hv,h₂,_,hm',he'⟩ := h.approx j R hr
  have hy : d.E * Real.exp (-d.κ*(R/ρ)) ≤ Meter.Drop.tail d (dist a b) := by
    unfold Meter.Drop.tail
    rw [mul_assoc,← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) d.small
    have hz : d.H ≤ dist a b / ρ := (le_div_iff₀ d.lower).mpr hij
    rw [show R/ρ = (dist a b/ρ)/8 by unfold R; ring]
    linarith only [mul_le_mul_of_nonneg_left hz d.decay.le]
  have hs := pow_le_pow_left₀ (mul_nonneg d.small (Real.exp_pos _).le) hy 2
  refine ⟨_,_,hm,hm',?_,hb,he.trans hs,he'.trans hs⟩
  let D := m.padding φ ι grid n
  have ht (x y : UnitTorus) (h : y ∈ testing R x) :
      Metric.closedBall y D ⊆ Metric.closedBall x (R+D) := by
    intro w hw
    exact Metric.mem_closedBall.mpr ((dist_triangle w y x).trans
      ((add_le_add (Metric.mem_closedBall.mp hw) (Metric.mem_closedBall.mp h)).trans
        (add_comm _ _).le))
  apply m.split_tape W φ ι grid n h.layer (A := testing R a) (B := testing R b)
    Metric.isClosed_closedBall.isCompact Metric.isClosed_closedBall.isCompact
    (ht a) (ht b) _ hu hv h₁ h₂
  apply Set.disjoint_left.mpr
  intro z hz hz'
  have ha := Metric.mem_closedBall.mp hz
  have hc := Metric.mem_closedBall.mp hz'
  have hd : 8*D ≤ dist a b := h.pad.trans hij
  have hp : 0 < dist a b := (mul_pos d.sep d.lower).trans_le hij
  rw [dist_comm z a] at ha
  unfold R at ha hc
  linarith only [ha,hc,hd,hp,dist_triangle a z b]

end GridDrop
end Critical.Shield.Method.Vary

