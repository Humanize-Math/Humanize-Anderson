import Critical.SpatialRestartTiltMassRead
import Critical.TransitArcBackSignal


noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tiltMassTestInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 600000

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


open Cubic.Feed.Scalar
open scoped ComplexConjugate


def plainMass (s₀ : ℝ) (X : Bloc) (j : ℕ) (u : ℝ) :=
  (Cubic.Feed.Z law₀ (h.records s₀ X j u) 0).re

def plainFeed (s₀ : ℝ) (X : Bloc) (j : ℕ) (u : ℝ) :=
  let V := h.records s₀ X j u
  let a := Readout.reference h.data
  (Cubic.Feed.center law₀ a u V + Cubic.Feed.P law₀ a u V 0 * Cubic.Feed.Z law₀ V 0).re

include hw in
theorem plainMass_deriv (hm : MovingProbes m)
    (s₀ : ℝ) (X : Bloc) (hj : j ≤ g.grid.k) (hy : y ∈ g.grid.arc j) :
    HasDerivAt (h.plainMass s₀ X j) (h.plainFeed s₀ X j y) y := by
  have hh := Cubic.Feed.zero_of_active (h.active hj hy) (h.safe_meas hj)
    (h.finite_jet hw hj (forward s₀ x.2.1 X)) (h.records_balanced hm s₀ X hj hy)
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt y hh.deriv

variable [StandardBorelSpace Ω] [Nonempty Ω]

omit [StandardBorelSpace Ω] [Nonempty Ω] in
include hw in
theorem mass_template (hm : MovingProbes m)
    (s₀ : ℝ) (X : Bloc) (hj : j ≤ g.grid.k) (hy : y ∈ g.grid.arc j)
    (hn : Wide N) (hx : ‖kinetic x‖ ≤ Tangent.Origin.root N/N)
    (ht : radiusTime y ≤ 1/N) (hs : 0 < σ) (hl : ‖L‖ ≤ 1) :
    let V := h.records s₀ X j y
    let H₀ := Tangent.Origin.root N
    Cubic.Ordered.tiers law₀ V H₀ (1/Real.sqrt N) (duoScale N σ) r y →
    PairReadings law₀ V N σ r y L →
    radiusTime y * ‖Cubic.Feed.Z law₀ V 0‖ ≤ 1/H₀^99 →
    radiusTime y * ‖Cubic.Feed.B law₀ V 0‖ ≤ σ*(1/H₀^29) →
    |radiusTime y * h.plainFeed s₀ X j y - 2*continuum*Cubic.Feed.Scalar.base law₀ V| ≤
        Drift.price*plainSlice N r y ∧
    |radiusTime y * h.massFeed s₀ X j y / σ -
      Drift.direction (Cubic.Feed.Scalar.base law₀ V) (Cubic.Feed.Scalar.mark law₀ V σ) L| ≤ Drift.price*markedSlice N r y := by
  intro V H₀ hq hr hz hb
  have hp := Cubic.Feed.series_of_active (h.active hj hy) (h.safe_meas hj)
    (h.finite_jet hw hj (forward s₀ x.2.1 X)) (h.records_balanced hm s₀ X hj hy)
  exact Drift.real_test hn (near_heat h hn hx) ht hs hl hp hq hr hz hb

end Room
end Gauge
end Critical.Shield.Method.Vary

