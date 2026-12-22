import Critical.TransitArcSourceActual
import Critical.TransitArcSourceTests

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcSourceMarkedInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Cubic.Feed (Low Covariances tangentSize pairSize)
open LinearFlow.Meter (metricSymbol)

def MarkedTests (h : g.Room (-M,x,0)) (s₀ : ℝ) (X : Bloc) (L : Coordinates.Kinetic)
    (r y N σ : ℝ) :=
  ∀ n ∈ Icc (g.grid.firstFace r) (g.grid.firstFace y), ∀ t ∈ g.grid.arc n, t ∈ Icc r y →
    let V := h.records s₀ X n t
    let G := tangentSize (Tangent.Origin.root N) σ
    radiusTime t*‖Cubic.Feed.B law₀ V 0‖ ≤ G ∧
    (∀ k, Low k → ‖Cubic.Feed.B law₀ V k + (metricSymbol L k : ℂ) - Cubic.Feed.B law₀ V 0‖ ≤ G) ∧
    Covariances law₀ (Readout.reference h.data) t V L (pairSize N σ r t)

theorem MarkedTests.source {h : g.Room (-M,x,0)} {s₀ : ℝ} {X : Bloc}
    (e : h.MarkedTests s₀ X L r y N σ)
    (h₀ : OrdinaryLaw W φ m B J R N) (p : Fit N M θ)
    (hi : MeanPath.Interior (g.sample x) P R u) (hx : Trajectory.Body.Safe β J M x)
    (q₀ : g.Shot y) (hy : y ≤ -(2*β)*M) :
    h.SourceTests s₀ X L r y N σ := by
  intro n hn t ht hu
  obtain ⟨hb,hk,hc⟩ := e n hn t ht hu
  obtain ⟨hm,hz⟩ := h₀ p hi hx h s₀ X (hn.2.trans q₀.bound) ht (hu.2.trans hy)
  exact ⟨⟨hm,hz,hb,hk⟩,hc⟩

end Room
end Gauge
end Critical.Shield.Method.Vary
