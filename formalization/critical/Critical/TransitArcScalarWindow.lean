import Critical.TransitArcScalarPrefixLate
import Critical.TransitArcScalarPathAxis
import Critical.SpatialRestartOrbitSpec
import Critical.TangentDuoSimultaneous
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcVariableLawInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 410000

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

local notation "a₀" => Readout.reference h.data
local notation "H₀" => Tangent.Origin.root N
open Cubic.Feed (Wide meanSize tangentSize pairSize)

open Cubic.Warm
open Cubic.Feed (duoScale Low)
open LinearFlow.Meter (metricSymbol)

variable [StandardBorelSpace Ω] [Nonempty Ω]
attribute [local instance] dual

variable {h} {e : State} {f d₀ : ℝ}
local notation "endTime" => -β*M

variable {U : ℝ} {hb : β ≤ 1/100000000}

structure ScalarWindow (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R f d₀ C N M : ℝ)
    (hb : β ≤ 1/100000000) : Prop where
  path : Board.PathInputs W φ m B J R f d₀ N M hb
  third : ThirdWindows W φ m B J R f d₀ N
  mean : MeanLift W φ m B J R f d₀ N
  tilt : TiltLift W φ m B J R f d₀ N
  fixed : Meter.Trace.FixedWindow N
  price : Cubic.Feed.Scalar.Drift.price ≤ Tangent.Origin.root N
  step : 0 < f
  cost : 0 ≤ C
  cap : C ≤ Tangent.Origin.root N
  terminal : C ≤ Real.exp (β/2*M)
  regular : 100 ≤ Real.log N
  left : Cubic.Feed.Early β M
  right : Cubic.Feed.Early (β/4) M
  large : 800 ≤ M
  mass : J ≤ M
  height : 320*R ≤ Tangent.Origin.root N
  nonnegative : 0 ≤ R
  positive : 0 ≤ J
  speed : 64*(J+40) ≤ Tangent.Origin.root N
  distance : 2*Real.log N ≤ β*M

theorem ScalarWindow.range (d : ScalarWindow W φ m B J R f d₀ C N M hb) (p : Fit N M θ) (g : Gauge W φ m B M) :
    let y := endTime-(3/5)*Real.log N
    let z := -(2*β)*M
    g.Shot (endTime) ∧ g.Shot y ∧
    Real.log (Tangent.Radii.radius N M θ 0) ≤ y ∧ y < endTime ∧ z ≤ y-Real.log N := by
  intro y z
  have h₀ : Real.log (Tangent.Radii.radius N M θ 0) ≤ z :=
    (first_early p).trans (by unfold z; linarith only [mul_le_mul_of_nonneg_right hb g.pos.le,g.pos])
  have h₁ : z ≤ y-Real.log N := by unfold z y; linarith only [d.distance,d.regular]
  have h₂ : y < endTime := by unfold y; linarith only [d.regular]
  have h₃ := h₀.trans (h₁.trans (sub_le_self y (Real.log_nonneg p.positive.le)))
  have h₄ := (duo_start p d.regular).trans h₃
  exact ⟨g.strip_shot (h₄.trans h₂.le) le_rfl,g.strip_shot h₄ h₂.le,h₃,h₂,h₁⟩

end Room
end Gauge
end Critical.Shield.Method.Vary
