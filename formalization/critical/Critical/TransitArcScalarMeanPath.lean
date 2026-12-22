import Critical.TransitArcScalarMeanRoute
import Critical.TransitArcScalarMeanCut
import Critical.TangentDuoSuffixPath
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcMeanPathInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



open Cubic.Feed.Scalar (MeanSlice early_terminal_mass real_mean)

def MeanPathSlices (h : g.Room (-M,x,0)) (e : State) (s₀ N σ y : ℝ) : Prop :=
  let r := Real.log s₀
  let i := g.grid.firstFace r
  let j := g.grid.firstFace y
  let X := readingVelocity s₀ x.2.1 e
  let V := h.records s₀ X
  ∀ l ∈ Icc i j, ∀ t ∈ g.grid.arc l, t ∈ Icc r y →
    ∀ n ∈ Icc l j, ∀ v ∈ g.grid.arc n, v ∈ Icc t y →
    ∀ L, h.kineticTrace s₀ X n v = σ • L → ‖L‖ ≤ 1 →
      MeanSlice law₀ (V l t) N σ r v t L

include hw in
theorem PathProbes.mean_path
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
    (hcut : y ≤ endTime-(3/5)*Real.log N) :
    h.MeanPathSlices e (Tangent.Radii.radius N M θ 0) N σ y := by
  let s₀ := Tangent.Radii.radius N M θ 0
  have ht := d.mean_travel hw w p hn hb hi hx q₀ q₁ hstart hy' fr hg' hs hsp he₁ he hlift ha hl
  have hm := d.damped_mass hw p hn hb hi hx he hs w.moving w.wide hR hN hC hterm q₁ hc fr hg' hsp
  let r := Real.log s₀
  let j := g.grid.firstFace y
  let X := readingVelocity s₀ x.2.1 e
  intro l hl' t ht' hu n hn' v hv hv' L htrace hL
  have hk : j ≤ g.grid.firstFace (endTime) := g.grid.first_le (hy'.le.trans q₁.arc.2)
  have hr : -M ≤ r := duo_start p hn
  obtain ⟨hl₀,_⟩ := duo_face g hr (hstart.trans_lt hy') (hl'.2.trans hk)
  refine ht.slice hl'.1 hn'.2 hn'.1 ht' hv hu.1 hv'.2 hv'.1 htrace hL ?_ ?_ ?_
  · exact real_mean (h.records_real hw hl₀.le s₀ X t)
      (LoopReflection.real_tangent h hw hl₀.le ht' s₀ X)
  · exact (hm l ⟨hl'.1,hl'.2.trans hk⟩ t ht' ⟨hu.1,hu.2.trans hy'.le⟩).trans
      (early_terminal_mass w.wide (hu.2.trans hcut) hC' hs.le)
  exact hz p hi hx h s₀ X hl₀ ht'

end Room
end Gauge
end Critical.Shield.Method.Vary
