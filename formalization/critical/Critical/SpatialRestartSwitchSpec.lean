import Critical.TransitArcJetMotion
import Critical.TransitArcScalarSixLift
import Critical.TransitArcScalarImprove

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcTurnSpecInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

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


open Tangent.Origin Tangent.Radii
variable {g : Gauge W φ m B M}

open Tangent
local notation "Bloc" => Tangent.Match.Velocity Lifts.MatrixData

namespace Room

variable (h : g.Room (-M,x,0)) (hw : ∀ᶠ u in 𝓝 (-M,x,(0:State)), g.Room u)


open Cubic.Warm
open Cubic.Feed (duoScale Wide ZeroTest tangentSize)
local notation "Input" => ℝ × State × State
local notation "Op" => UnitTorusOperator
variable {U : (ℕ → Ω) → Op} {p₀ : Shot.MotionData g U} {c₀ d₀ f : ℝ}


variable [StandardBorelSpace Ω] [Nonempty Ω]
attribute [local instance] dual
local notation "η₁" => (1/100000000 : ℝ)


open Cubic.Ordered (Jumps)

/-- Insertion costs for a pair of physical records, before any choice of
Fourier modes. The compensating motions on the two faces may differ. -/
def RawTurns (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R f d C N : ℝ) : Prop :=
  ∀ {M θ : ℝ} {g : Gauge W φ m B M} {x : State} {u σ t y : ℝ} {i : ℕ},
    Fit N M θ → MeanPath.Interior (g.sample x) P R u → Trajectory.Body.Safe β J M x →
    ∀ (h : g.Room (-M,x,0)) (X : Bloc),
    g.FreeLevel x → g.Shot y → y < -β*M → g.grid.firstFace y < g.grid.k →
    ‖x.2.1‖ ≤ 1 → 0 ≤ σ → ‖forward t x.2.1 X‖ ≤ Real.exp (7*M)*σ →
    (∀ j ∈ Finset.Ico i (g.grid.firstFace y), ∀ hj : j+1 < g.grid.k,
      -M ≤ g.grid.logPoint (j+1) ∧
      h.DuoProbe ((show j < g.grid.k from hj.le).le) (g.grid.arc_right j) (forward t x.2.1 X) N σ f d ∧
      h.DuoProbe hj.le (g.grid.arc_left (j+1)) (forward t x.2.1 X) N σ f d ∧
      h.RawSwitch (show j < g.grid.k from hj.le) (forward t x.2.1 X) σ f C) →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι], 1 ≤ Fintype.card ι → Fintype.card ι ≤ 5 →
    ∀ p q : ι → Grid 4,
      Jumps p q g.grid.logPoint (Cubic.Ordered.basic law₀ (h.records t X) p q)
        i (g.grid.firstFace y) (fun _ => Real.exp (-f*N/64)) ∧
      Jumps p q g.grid.logPoint (Cubic.Ordered.marked law₀ (h.records t X) p q)
        i (g.grid.firstFace y) (fun _ => Real.exp (-f*N/64)*σ)

end Room
end Gauge
end Critical.Shield.Method.Vary

