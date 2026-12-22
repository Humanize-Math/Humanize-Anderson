import Critical.TransitArcCellSquare
import Critical.TransitArcCellSegment

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance firstCellSameInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 670000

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

open Critical.Trajectory.FirstContact.Outer.Residual
local notation "Op" => UnitTorusOperator

local notation "H₀" => UnitTorusL2
local notation "P₀" => Seed.product P
variable {D' ε H E : ℝ} {n : ℕ}


variable {f g : H₀} {x' : State} {d : ℝ} {a₁ a₂ : UnitTorus}


local notation "Z₀" => Tape 0


namespace Room
variable {s} (h : s.Room (-N,x,0)) (h' : s.Room (-N,x',0))

theorem firstDeck_same : h.firstDeck = h'.firstDeck := by
  funext z k
  change m.entry W φ h.data.i s.grid k.val (restore W z) =
    m.entry W φ h'.data.i s.grid k.val (restore W z)
  cases k.val with
  | zero => rw [entry,entry,restore_field,restore_field,h.epsilon,h'.epsilon]
  | succ k => rfl

theorem first_short (hk : ‖kinetic x‖ ≤ β/1024) :
    Meter.ShortBase (h.play 0 0) h.data.G (s.grid.t 0) := by
  refine ⟨h.cube,?_,h.firstDeck_principal,?_,?_⟩
  · rw [h.point_eq.2.2]
    exact Trajectory.Body.cube x (hk.trans (by linarith only [q.short]))
  · intro z
    rw [s.grid.start]
    exact h.read_clip 0 z
  intro z ψ u
  exact base_commutes h.data.i B h.data.c h.data.kinetic 0 z (unitTorusExponentialWeight ψ) u

end Room
end Gauge
end Critical.Shield.Method.Vary
