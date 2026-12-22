import Critical.TransitArcSideScreen
import Critical.TransitArcSideLine

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcSideMeasureInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 270000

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

variable {y : ℝ}


open Meter.Trace.Growth



open scoped ContinuousMap

open Meter.Drop
namespace Room
variable {s} (h : s.Room (-N,x,0)) {x' : State} (h' : s.Room (-N,x',0)) {n l : ℕ}

local notation "Tape₀" => Critical.Shield.Method.Tape

local notation "τₗ" => s.grid.t (l+1)
local notation "δ₀" => 10*q.setup.δ
local notation "par" => fun x : State => ((-N,x,0) : ℝ × State × State)


variable {X E : ℝ}
local notation "w₀" => Real.sqrt (s.grid.t (n+1))
local notation "g₀" => gateRate m switch_exists.choose

variable {Z θ₁ : ℝ} {d : GridDrop.Rates β C Z θ₁}

theorem desk_screen (v : s.ReplayWindow J d) (k : ShortBudget q B J Z N)
    (hn : n < s.grid.k) (hl : l = n ∨ l = n+1)
    (hx : ‖kinetic x‖ ≤ β/1024) (ha : ‖a‖ ≤ β/2048) (hL : ‖L‖ ≤ 1)
    (hu : 0 < u) (hs : u ≤ 1/v.X^3)
    (i : Fin (s.grid.tiles n).n) (z : Tape₀ n) :
    |h.sideSlope h n l a L u i z| ≤ 64*shortFund β N^8 := by
  have hh := h.begin_step (n:=n) h v.account v.formula v.large v.gate hu hs
    (by rw [dist_self]; positivity)
  have he := h.desk_pair h hn hl hx hx ha hL v.step v.gap v.potential
    (v.scale.pi _ (s.grid.last _ hn)) hh (by intro i j; simp)
  have hb := q.beta
  refine he.screen_read v.bound (v.short_radius hn) ?_ (by positivity)
    (Real.sq_sqrt (s.grid.pos _).le) _ i z
  refine le_trans ?_ k.price.derivative
  unfold Meter.responsePrice
  gcongr <;> positivity

include h in
theorem screen_pulse (hi : Trajectory.Body.Inside N x) (v : s.ReplayWindow J d) (k : ShortBudget q B J Z N)
    (hn : n < s.grid.k) (hl : l = n ∨ l = n+1)
    (hx : ‖kinetic x‖ ≤ β/1024) (ha : ‖a‖ ≤ β/2048) (hL : ‖L‖ ≤ 1)
    (σ : ℝ) (i : Fin (s.grid.tiles n).n) (z : ℕ → Ω) :
    |cellPulse (s.grid.tiles n) (s.gridPhase l x) (s.grid.t (n+1)) a L 0 σ i z| ≤
      64*shortFund β N^8 := by
  have hp := q.beta
  have hw (a : Coordinates.Kinetic) (ha : ‖a‖ ≤ β/1024) :
      Meter.Secure (s.gridPhase l x) (s.grid.t (n+1)) a (s.grid.t (n+1)/(β/2)) := by
    rcases hl with rfl|rfl
    · exact (s.gap_at_right hn hi hx ha).origin
    exact (s.gap_gridPhase hn hi hx ha).origin
  have hX : 0 < v.X := lt_of_lt_of_le (by norm_num) v.large
  have hs : ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < u ∧ u ≤ 1/v.X^3 :=
    (show ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < u from self_mem_nhdsWithin).and
      (mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (by positivity)))
  let f := fun _ : ℝ => s.gridPhase l x
  have hm : ∀ᶠ u in 𝓝[>] (0:ℝ),
      Meter.Secure (f (shiftBy 0 σ u)) (s.grid.t (n+1)) (a+u • L) (s.grid.t (n+1)/(β/2)) := by
    filter_upwards [hs] with u hu
    apply hw
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,Real.norm_of_nonneg hu.1.le]
    linarith only [ha,hu.2.trans v.step,mul_le_of_le_one_right hu.1.le hL]
  have hr := side_limit (σ:=σ) (P:=0) (b:=f) (r:=0) (z:=z) (s.grid.tiles n) i (s.grid.pos (n+1))
    (ha.trans (by linarith only [q.short])) hL
    (Eventually.of_forall fun _ => hw a (ha.trans (by linarith only [hp]))) hm
    (hasDerivAt_const (0:ℝ) (Meter.reaction (s.gridPhase l x) (s.grid.t (n+1)) a z))
  refine le_of_tendsto hr.abs ?_
  filter_upwards [hs] with u hu
  rw [h.side_code h (f:=f) (r:=0) (σ:=σ) (u:=u) hl rfl rfl]
  exact h.desk_screen v k hn hl hx ha hL hu.1 hu.2 i _

end Room
end Gauge
end Critical.Shield.Method.Vary
