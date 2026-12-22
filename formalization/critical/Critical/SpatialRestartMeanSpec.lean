import Critical.SpatialRestartPairSpec
import Critical.TangentThermalRestore
import Critical.TransitArcLoopReflection
import Critical.TransitArcSourceValue
import Critical.FastKinetic



noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance switchHeaderMeanSpecFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 650000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

namespace Warm
set_option synthInstance.maxSize 1024
open ProbabilityTheory
open scoped NNReal
local notation "χ" => compactTorusCharacter 1

local notation "ν" => Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus)
variable {s : ℝ} {Q : Measure UnitTorus}
local instance switchHeaderMeanSpecProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
variable {r d b C A B g H : ℝ} {n : ℕ} {u : ℂ}
open scoped ENNReal

open Shield.Alarm.OffBall Shield.Method
variable {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {ι : Type} {x y : ι → UnitTorus} {R δ : ℝ} {ε : ℝ → ℝ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

local notation "π₄" => Measure.prod (ν) (ν)
variable {U : Tap → Slot Ω} {V : Channels Ω} {σ N : ℝ} {k i j l a' : I}

open LinearFlow.Meter (metricSymbol)
open Match (project)

/-- Low frequency remainder after subtracting the measured mass and the ten measured
coefficients of the quadratic form. -/
def MeasuredMean (μ : Measure Ω) (V : Channels Ω) (s N σ : ℝ) : Prop :=
  ∀ k : I, s*frequency k ≤ 1 →
    s*‖Feed.Z μ V k - Feed.Z μ V 0 + (metricSymbol (project (fun l => (Feed.Z μ V l).re)) k:ℂ)‖ ≤
      (Origin.root N)^5/Real.sqrt N * (s*frequency k)^2 ∧
    s*‖Feed.B μ V k - Feed.B μ V 0 + (metricSymbol (project (paired μ V)) k:ℂ)‖ ≤
      (Origin.root N)^15*σ * (s*frequency k)^2

end Warm
end Critical.Tangent.Cubic

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance sharpMeanSpecFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Cubic.Warm
open Cubic.Feed (duoScale Wide ZeroTest tangentSize)
local notation "Input" => ℝ × State × State
local notation "Op" => UnitTorusOperator
variable {U : (ℕ → Ω) → Op} {p₀ : Shot.MotionData g U} {c₀ d₀ f : ℝ}


variable [StandardBorelSpace Ω] [Nonempty Ω]
attribute [local instance] dual
local notation "η₁" => (1/100000000 : ℝ)




def MeanLift (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R f d₀ N : ℝ) : Prop :=
  ∀ {M θ : ℝ} {g : Gauge W φ m B M} {x : State} {u σ : ℝ},
    Fit N M θ → MeanPath.Interior (g.sample x) P R u → Trajectory.Body.Safe β J M x →
    ∀ (h : g.Room (-M,x,0)), (∀ᶠ u in 𝓝 (-M,x,(0:State)), g.Room u) → 0 ≤ σ →
    ∀ (s₀ : ℝ) (X : Bloc) {j : ℕ} (hj : j < g.grid.k) {y : ℝ} (hy : y ∈ g.grid.arc j),
      -M ≤ y → y < -β*M → h.DuoProbe hj.le hy (forward s₀ x.2.1 X) N σ f d₀ →
      MeasuredMean law₀ (h.records s₀ X j y) (radiusTime y) N σ


end Room
end Gauge
end Critical.Shield.Method.Vary

