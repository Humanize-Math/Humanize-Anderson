import Critical.TransitArcShiftedLaw

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcShiftTapeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local notation "τ" => RealAxis.HeatSymbol.time

open Meter.Trace.Growth


open Meter.Drop

namespace Room
variable {s} (h : s.Room (-N,x,0)) {x' : State} (h' : s.Room (-N,x',0)) {n l : ℕ}

local notation "Tape₀" => Critical.Shield.Method.Tape

theorem desk_same (n : ℕ) :
    m.restoredTape W φ h.data.i s.grid n = m.restoredTape W φ h'.data.i s.grid n := by
  funext z k
  change m.entry W φ h.data.i s.grid k.val (restore W z) =
    m.entry W φ h'.data.i s.grid k.val (restore W z)
  cases k.val with
  | zero => rw [entry,entry,restore_field,restore_field,h.epsilon,h'.epsilon]
  | succ k => rfl

theorem desk_reaction (hl : l = n ∨ l = n+1) (a : Coordinates.Kinetic) (z : ℕ → Ω) :
    Meter.reaction (s.gridPhase l x) (s.grid.t (n+1)) a z =
      Meter.reaction (h.play n l) (s.grid.t (n+1)) a (m.restoredTape W φ h.data.i s.grid n z) := by
  have he : (s.gridPhase l x).A z = (h.play n l).A (m.restoredTape W φ h.data.i s.grid n z) := by
    ext y : 1
    rw [Sample.apply,Sample.apply,h.principal_gridPhase,h.desk_ref]
    rcases hl with rfl | rfl
    · rw [h.desk_pre]
    rw [h.desk_post]
  rw [Meter.reaction,Meter.reaction,he]

def deskRead (n : ℕ) (a : Coordinates.Kinetic) :=
  cellRead (s.grid.tiles n) (h.play n n) (s.grid.t (n+1)) a

def deskJump (n : ℕ) (a : Coordinates.Kinetic) :=
  tile (s.grid.tiles n) (fun _ => h.play n n) (fun _ => h.play n (n+1)) 0 (s.grid.t (n+1)) a

theorem desk_value (a : Coordinates.Kinetic) (n : ℕ) (i : Fin (s.grid.tiles n).n) (z : ℕ → Ω) :
    cellRead (s.grid.tiles n) (s.gridPhase n x) (s.grid.t (n+1)) a i z =
      h.deskRead n a i (m.restoredTape W φ h.data.i s.grid n z) := by
  rw [deskRead,cellRead,cellRead,h.desk_reaction (n:=n) (Or.inl rfl)]

theorem desk_change {X Y : ℝ → Modes.Sample (ℕ → Ω)}
    (hb : X r = s.gridPhase n x) (hf : Y r = s.gridPhase (n+1) x)
    (a : Coordinates.Kinetic) (i : Fin (s.grid.tiles n).n) (z : ℕ → Ω) :
    tile (s.grid.tiles n) X Y r (s.grid.t (n+1)) a i z =
      h.deskJump n a i (m.restoredTape W φ h.data.i s.grid n z) := by
  simp only [deskJump,tile,correction,hb,hf,h.desk_pre,h.desk_post,
    h.desk_reaction (n:=n) (l:=n) (Or.inl rfl),h.desk_reaction (n:=n) (l:=n+1) (Or.inr rfl)]

end Room
end Gauge
end Critical.Shield.Method.Vary
