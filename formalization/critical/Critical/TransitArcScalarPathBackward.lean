import Critical.TransitArcScalarPathFollowing
import Critical.TransitArcScalarMassBulk
import Critical.SpatialRestartTiltMassRates
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcMeanBackwardInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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





open Cubic.Feed.Scalar (MassRates Following Comparison BackwardMass
  actualAxis mass_fees terminal_price)

include hw in
theorem PathProbes.backward_mass
    (d : h.PathProbes e (Tangent.Radii.radius N M θ 0) N σ f d₀)
    (w : ThirdWindows W φ m B J R f d₀ N)
    (p : Fit N M θ) (hn : 100 ≤ Real.log N) (hb : β ≤ 1/100000000)
    (hi : MeanPath.Interior (g.sample x) P R u) (hx : Trajectory.Body.Safe β J M x)
    (q₀ : g.Shot y) (q₁ : g.Shot (endTime))
    (hstart : Real.log (Tangent.Radii.radius N M θ 0) ≤ y) (hy' : y < endTime)
    (fr : g.FreeLevel x) (hg' : ‖x.2.1‖ ≤ 1) (hs : 0 < σ)
    (hsp : ‖((0:ℝ),e,(0:State))‖ ≤ Real.exp (7*M)*σ)
    (he : EvidenceLift W φ m B J R f d₀ N)
    (hc : BackLaw W φ m B f d₀ M)
    (hR : 0 ≤ R) (hN : 320*R ≤ H₀)
    (hC : 0 ≤ C) (hC' : C ≤ H₀) (hterm : g.TerminalControl x e (C*σ))
    (hcut : y ≤ endTime-(3/5)*Real.log N)
    (hsmall : ‖kinetic x‖ ≤ Tangent.Origin.root N/N)
    (hcost : Cubic.Feed.Scalar.Drift.price ≤ H₀) :
    let t := Tangent.Radii.radius N M θ 0
    let r := Real.log t
    let i := g.grid.firstFace r
    let j := g.grid.firstFace y
    let X := readingVelocity t x.2.1 e
    let V := h.records t X
    Following law₀ V (Readout.reference h.data) g.grid.logPoint i j N σ r y →
    Comparison law₀ V g.grid.logPoint i j N σ r y f →
    Cubic.Feed.Each g.grid.logPoint i j r y (fun n z =>
      BackwardMass law₀ (V n z) N σ r y z (actualAxis law₀ V σ n z)) := by
  intro t r i j X V hh hcomp
  have hk : j ≤ g.grid.firstFace (endTime) := g.grid.first_le (hy'.le.trans q₁.arc.2)
  have hr : -M ≤ r := duo_start p hn
  have hm := d.damped_mass hw p hn hb hi hx he hs w.moving w.wide hR hN hC hterm q₁ hc fr hg' hsp
  have hj := d.ordered_jumps p hn hb hi hx w.turns fr hg' hs.le hsp q₀ q₁ hstart hy'
    (by decide : 1 ≤ Fintype.card (Fin 1)) (by decide) (fun _ => 0) (fun _ => 0)
  refine hh.backward hcomp ?_ (mass_fees w.wide hs w.tiny hcomp.count hj) ?_
  · intro n hn' z hz hu
    obtain ⟨hl,_⟩ := duo_face g hr (hstart.trans_lt hy') (hn'.2.trans hk)
    have hdata := hh.readings n hn' z hz hu
    have hu' := (Cubic.Feed.Scalar.earlier_radius hu.2).trans hh.small
    have hv := h.mass_rates hw w.moving t X hl.le hz w.wide hcost hsmall hu' hs
      (hh.directions.small n hn' z hz hu) (hh.tiers n hn' z hz hu) hdata.pairs
      hdata.center.plain (by rw [← mul_div_assoc,mul_one];exact hdata.center.marked)
    exact ⟨_,_,hv⟩
  exact (hm j ⟨hcomp.index,hk⟩ y q₀.arc ⟨hstart,hy'.le⟩).trans
    (terminal_price w.wide hcut hC' hs.le)

end Room
end Gauge
end Critical.Shield.Method.Vary
