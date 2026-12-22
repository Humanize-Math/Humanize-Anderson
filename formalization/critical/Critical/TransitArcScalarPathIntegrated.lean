import Critical.TransitArcScalarPathBackward
import Critical.TransitArcScalarPathBulk
import Critical.TransitArcScalarLongCompare
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcMeanWholeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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





open Cubic.Feed.Scalar (SplitSpeed Comparison)
include hw in
theorem PathProbes.integrated
    (d : h.PathProbes e (Tangent.Radii.radius N M θ 0) N σ f d₀)
    (w : ThirdWindows W φ m B J R f d₀ N)
    (p : Fit N M θ) (hn : 100 ≤ Real.log N) (hb : β ≤ 1/100000000)
    (hi : MeanPath.Interior (g.sample x) P R u) (hx : Trajectory.Body.Safe β J M x)
    (q₀ : g.Shot y) (q₁ : g.Shot (endTime))
    (hstart : Real.log (Tangent.Radii.radius N M θ 0) ≤ y) (hy' : y < endTime)
    (fr : g.FreeLevel x) (hg' : ‖x.2.1‖ ≤ 1) (hs : 0 < σ)
    (hsp : ‖((0:ℝ),e,(0:State))‖ ≤ Real.exp (7*M)*σ)
    (he₁ : Cubic.Feed.Early β M) (he : EvidenceLift W φ m B J R f d₀ N)
    (hlift : MeanLift W φ m B J R f d₀ N)
    (ha : TurnPrices W φ m B J R f d₀ N)
    (hl : TurnLaw W φ m B f d₀ M) (hc : BackLaw W φ m B f d₀ M)
    (hz : AllModes W φ m B J R N) (hR : 0 ≤ R) (hN : 320*R ≤ H₀)
    (hC : 0 ≤ C) (hC' : C ≤ H₀) (hterm : g.TerminalControl x e (C*σ))
    (hcut : y ≤ endTime-(3/5)*Real.log N)
    (htilt : TiltLift W φ m B J R f d₀ N)
    (hcost : Cubic.Feed.Scalar.Drift.price ≤ H₀)
    (hsmall : ‖kinetic x‖ ≤ Tangent.Origin.root N/N) :
    let t := Tangent.Radii.radius N M θ 0
    let r := Real.log t
    let i := g.grid.firstFace r
    let j := g.grid.firstFace y
    let X := readingVelocity t x.2.1 e
    let V := h.records t X
    Cubic.Feed.Scalar.Tilt.Initial law₀ (V i r) N σ (radiusTime r) →
    Cubic.Feed.Each g.grid.logPoint i j r y (fun n z => ‖h.kineticTrace t X n z‖ ≤ σ) →
    Comparison law₀ V g.grid.logPoint i j N σ r y f ∧
      Cubic.Feed.Each g.grid.logPoint i j r y (fun n t' => ∀ k,
        SplitSpeed law₀ (Readout.reference h.data) (V n) N σ r t' k) →
    Cubic.Feed.Scalar.Integrated law₀ V (Readout.reference h.data) g.grid.logPoint i j N σ r y := by
  intro t r i j X V h₀ hbound hcompare
  have hh := d.following hw w p hn hb hi hx q₀ q₁ hstart hy' fr hg' hs hsp he₁ he hlift
    ha hl hc hz hR hN hC hC' hterm hcut htilt hsmall h₀ hbound
  have hg := d.backward_mass hw w p hn hb hi hx q₀ q₁ hstart hy' fr hg' hs hsp he hc
    hR hN hC hC' hterm hcut hsmall hcost hh hcompare.1
  exact ⟨hh,hh.tracking hcompare.1 hcompare.2,hg⟩

end Room
end Gauge
end Critical.Shield.Method.Vary
