import Critical.TransitArcSideQuiet
import Critical.TransitArcSideLift

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcSideSamplesInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem side_lift (v : s.ReplayWindow J d) (hn : n < s.grid.k) (hl : l = n ∨ l = n+1)
    (b : Meter.ReplayPair (h.play n l) (h'.play n l) h.data.G h'.data.G a L
      w₀ (s.grid.t (n+1)) (β/2) heatCost v.X u) {f : ℝ → Modes.Sample (ℕ → Ω)}
    (hb : f r = s.gridPhase l x) (hb' : f (shiftBy r σ u) = s.gridPhase l x') :
    Nonempty (GridDrop.SideLift (s.dropBudget d n hn) W φ m h.data.i s.grid n
      (s.grid.tiles n) (cellSlope (s.grid.tiles n) f r (s.grid.t (n+1)) a L σ u)) := by
  refine ⟨⟨hn,(h.desk_geometry v.geometric v.scale hn).1,h.sideSlope h' n l a L u,
    h.side_code h' hl hb hb',?_,?_,?_⟩⟩
  · intro i
    exact measurable_const.mul ((read_measurable _ b.safe' i).sub (read_measurable _ b.safe i))
  · intro i z
    exact (h.side_bounds h' v hn hl b i _ le_rfl z z (fun _ _ _ => rfl)).1
  intro i R hr z z' hz
  exact (h.side_bounds h' v hn hl b i R hr z z' hz).2

end Room
end Gauge
end Critical.Shield.Method.Vary
