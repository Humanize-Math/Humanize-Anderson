import Critical.TransitArcScalarCrudeWindows
import Critical.TransitArcScalarFrequency
import Critical.TransitArcScalarActualSpeed

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcOrderedPriceInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
variable {ι : Type} [Fintype ι] [DecidableEq ι]

include hw in
theorem speed_of_probe (hlift : CrudeLift W φ m B J R f d₀ N)
    (hm : MovingProbes m) (p : Fit N M θ)
    (hi : MeanPath.Interior (g.sample x) P R u) (hx : Trajectory.Body.Safe β J M x)
    (hn : Wide N) (hs : 0 ≤ σ) (s₀ : ℝ) (X : Bloc)
    (hj : j < g.grid.k) (hy : y ∈ g.grid.arc j)
    (hl : -M ≤ y) (hu : y < -β*M)
    (hd : h.DuoProbe hj.le hy (forward s₀ x.2.1 X) N σ f d₀)
    (hc : Fintype.card ι ≤ 5) (k l : ι → Grid 4) :
    let V := h.records s₀ X j
    let Z := Cubic.Ordered.tube (radiusTime y) k l
    let n := Fintype.card ι
    let K := Tangent.Origin.root N
    let g₀ := 1/Real.sqrt N
    let F := fun t => Cubic.Ordered.raw law₀ (Cubic.Ordered.nodes (V t) k l)
    let G := fun t => Cubic.Ordered.linear law₀ (Cubic.Ordered.nodes (V t) k l)
    DifferentiableAt ℝ F y ∧ DifferentiableAt ℝ G y ∧
    Z * ‖deriv F y‖ ≤ Cubic.Ordered.width (radiusTime y) n * (K^3*g₀^(n+1)) ∧
    Z * ‖deriv G y‖ ≤ Cubic.Ordered.width (radiusTime y) n * (K^3*(duoScale N σ*g₀^n)) := by
  have ht := hlift p hi hx h hw hs s₀ X hj hy hl hu hd
  exact (h.active hj.le hy).ordered_speed (v:=(forward s₀ x.2.1 X).2.1)
    (h.safe_meas hj.le) (h.finite_jet hw hj.le (forward s₀ x.2.1 X)) ht hc hn.2.1 hn.2.2
    (by positivity) (show 0 ≤ duoScale N σ by unfold duoScale;positivity)
    (h.records_frequency hm s₀ X hj.le hy) k l

end Room
end Gauge
end Critical.Shield.Method.Vary
