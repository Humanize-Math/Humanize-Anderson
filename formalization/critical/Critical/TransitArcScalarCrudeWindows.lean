import Critical.TransitArcScalarSixWindows
import Critical.TransitArcScalarCoarse

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcCrudeLiftInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


def CrudeLift (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R f d₀ N : ℝ) : Prop :=
  ∀ {M θ : ℝ} {g : Gauge W φ m B M} {x : State} {u σ : ℝ},
    Fit N M θ → MeanPath.Interior (g.sample x) P R u → Trajectory.Body.Safe β J M x →
    ∀ (h : g.Room (-M,x,0)), (∀ᶠ u in 𝓝 (-M,x,(0:State)), g.Room u) → 0 ≤ σ →
    ∀ (s₀ : ℝ) (X : Bloc) {j : ℕ} (hj : j < g.grid.k) {y : ℝ} (hy : y ∈ g.grid.arc j),
      -M ≤ y → y < -β*M → h.DuoProbe hj.le hy (forward s₀ x.2.1 X) N σ f d₀ →
      Cubic.Ordered.crude law₀ (h.records s₀ X j y) (radiusTime y) (Tangent.Origin.root N)
        (1/Real.sqrt N) (duoScale N σ)

theorem crude_windows
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup)
    (b : Family m) (hb : 0 < B) (hT : TalentiSharpSobolev4) {R : ℝ} :
    ∀ᶠ J in atTop, ∀ f > (0:ℝ), ∀ d ≥ (0:ℝ),
      ∀ᶠ N in atTop, CrudeLift W φ m B J R f d N := by
  filter_upwards [six_windows W φ m b hb hT (R:=R)] with J hJ f hf d hd
  obtain ⟨K,hK⟩ := hJ f hf d hd
  filter_upwards [hK,Cubic.Warm.six_costs K,eventually_ge_atTop (1:ℝ)] with N h₀ hc hn
  intro M θ g x u σ p hi hx h hw hs s₀ X j hj y hy hl hu hp
  have ht := h₀ p hi hx h hw hs s₀ X hj hy hl hu hp
  exact Cubic.Ordered.coarse hc hn (Alarm.Mass.pos y) (by positivity)
    (show 0 ≤ duoScale N σ by unfold duoScale;positivity) ht

end Room
end Gauge
end Critical.Shield.Method.Vary
