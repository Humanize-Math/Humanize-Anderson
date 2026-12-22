import Critical.TransitArcSideRead
import Critical.TransitArcReplayLift

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcSideTapeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def sideSlope (n l : ℕ) (a L : Coordinates.Kinetic) (u : ℝ)
    (i : Fin (s.grid.tiles n).n) (z : Tape₀ n) :=
  Meter.replayRead (s.grid.tiles n) i (h.play n l) (h'.play n l) a L (s.grid.t (n+1)) u z

theorem side_code (hl : l = n ∨ l = n+1) {f : ℝ → Modes.Sample (ℕ → Ω)}
    (hb : f r = s.gridPhase l x) (hb' : f (shiftBy r σ u) = s.gridPhase l x')
    (i : Fin (s.grid.tiles n).n) (z : ℕ → Ω) :
    cellSlope (s.grid.tiles n) f r (s.grid.t (n+1)) a L σ u i z =
      h.sideSlope h' n l a L u i (m.restoredTape W φ h.data.i s.grid n z) := by
  rw [cellSlope,hb,hb',cellRead,cellRead,h.desk_reaction hl,h'.desk_reaction hl,h'.desk_same h]
  rfl

theorem side_bounds (v : s.ReplayWindow J d) (hn : n < s.grid.k) (hl : l = n ∨ l = n+1)
    (b : Meter.ReplayPair (h.play n l) (h'.play n l) h.data.G h'.data.G a L
      w₀ (s.grid.t (n+1)) (β/2) heatCost v.X u) (i : Fin (s.grid.tiles n).n)
    (R : ℝ) (hr : Z*N*w₀/8 ≤ R) (z z' : Tape₀ n)
    (hz : ∀ l, ∀ x ∈ testing R ((s.grid.tiles n).center i), (z l x).re = (z' l x).re) :
    let F := h.sideSlope h' n l a L u i
    |F z| ≤ Real.exp (C*N)/2 ∧
      |F z-F z'| ≤ Real.exp (C*N)/2 * Real.exp (-θ₁*(R/w₀)) := by
  have hh := (h.desk_geometry v.geometric v.scale hn).2
  have hc : m.cellRadius s.grid ⌊N⌋₊ n ≤ R/2 := by linarith only [hh,hr]
  obtain ⟨hw,h₀⟩ := h.desk_agree hn v.scale.floor hc z z' hz
  have h₁ := (h'.desk_agree hn v.scale.floor hc z z' hz).2
  have hp : 0 ≤ R := by linarith only [hw,b.width]
  obtain ⟨h₂,h₃⟩ := Meter.side_read b b v.bound v.price hp (h₀ _ hl) (h₁ _ hl)
    (Real.sq_sqrt (s.grid.pos _).le) (v.time hn)
  have he := div_le_div_of_nonneg_right v.estimate (by norm_num : (0:ℝ) ≤ 2)
  refine ⟨h₂.trans he,h₃.trans (mul_le_mul he ?_ Meter.replayTail_pos.le (by positivity))⟩
  rw [Meter.replayTail,neg_mul]
  exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right v.small
    (div_nonneg hp b.width.le)))

end Room
end Gauge
end Critical.Shield.Method.Vary
