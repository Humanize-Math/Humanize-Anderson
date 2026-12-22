import Critical.TransitArcScalarPathIntegrated
import PaperAlignment.CommonSafeMassPath
import PaperAlignment.CommonSafeFollowing

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance commonSafePathFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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




open Cubic.Feed.Scalar (MeanSlice SafeFollowing actualAxis axis_scale small_origin early_terminal_mass)
include hw in
theorem PathProbes.safe_following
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
    (hsmall : ‖kinetic x‖ ≤ 1/Tangent.Origin.root N^50) :
    let t := Tangent.Radii.radius N M θ 0
    let r := Real.log t
    let i := g.grid.firstFace r
    let j := g.grid.firstFace y
    let X := readingVelocity t x.2.1 e
    let V := h.records t X
    Cubic.Feed.Scalar.Tilt.Initial law₀ (V i r) N σ (radiusTime r) →
    Cubic.Feed.Each g.grid.logPoint i j r y (fun n z => ‖h.kineticTrace t X n z‖ ≤ σ) →
    SafeFollowing law₀ V (Readout.reference h.data) g.grid.logPoint i j N σ r y := by
  intro t r i j X V h₀ hbound
  have ht := d.mean_travel hw w p hn hb hi hx q₀ q₁ hstart hy' fr hg' hs hsp he₁ he hlift ha hl
  have hm := d.damped_mass hw p hn hb hi hx he hs w.moving w.wide hR hN hC hterm q₁ hc fr hg' hsp
  have hmean := d.mean_path hw w p hn hb hi hx q₀ q₁ hstart hy' fr hg' hs hsp he₁ he hlift ha hl hc
    hz hR hN hC hC' hterm hcut
  have hrows := d.safe_pair_rows hw w htilt p hn hb hi hx hs q₀ q₁ hstart hy' fr hg' hsp hsmall h₀
  have hd := ht.directions hs hbound
  have hk : j ≤ g.grid.firstFace (endTime) := g.grid.first_le (hy'.le.trans q₁.arc.2)
  have hr : -M ≤ r := duo_start p hn
  have hsm := (he₁.small y hy'.le).trans (one_div_le_one_div_of_le
    (zero_lt_one.trans p.positive) p.low)
  have htiers := d.tiers hw p hn hb hi hx w.lift w.moving w.wide hs q₀ q₁ hstart hy'
    w.tiny w.count w.turns fr hg' hsp
  refine ⟨hd,?_,hsm,htiers,?_,safe_near_heat h w.wide hsmall,?_⟩
  · intro n hn' z hz' hu
    obtain ⟨h₁,_⟩ := duo_face g hr (hstart.trans_lt hy') (hn'.2.trans hk)
    let L₀ := actualAxis law₀ V σ n z
    have hL : ‖L₀‖ ≤ 1 := hd.small n hn' z hz' hu
    have htrace : h.kineticTrace t X n z = σ • L₀ :=
      axis_scale hs (fun l v => Cubic.paired law₀ (V l v)) n z
    have hprior : Cubic.Feed.Each g.grid.logPoint i n r z (fun l v =>
        MeanSlice law₀ (V l v) N σ r z v L₀) := by
      intro l hl' v hv hv'
      exact hmean l ⟨hl'.1,hl'.2.trans hn'.2⟩ v hv ⟨hv'.1,hv'.2.trans hu.2⟩ n
        ⟨hl'.2,hn'.2⟩ z hz' ⟨hv'.2,hu.2⟩ L₀ htrace hL
    refine ⟨⟨?_,?_⟩,hprior n ⟨hn'.1,le_rfl⟩ z hz' ⟨hu.1,le_rfl⟩,
      hrows n hn' z hz' hu L₀ hL hprior⟩
    · exact (h.ordinary_sharp t X h₁.le hz' hi hx p hR).trans (small_origin w.wide hN)
    exact (hm n ⟨hn'.1,hn'.2.trans hk⟩ z hz' ⟨hu.1,hu.2.trans hy'.le⟩).trans
      (early_terminal_mass w.wide (hu.2.trans hcut) hC' hs.le)
  · intro n hn' z hz' _
    obtain ⟨h₁,_⟩ := duo_face g hr (hstart.trans_lt hy') (hn'.2.trans hk)
    exact Cubic.Feed.loops_of_active (h.active h₁.le hz') (h.safe_meas h₁.le)
      (h.finite_jet hw h₁.le (forward t x.2.1 X))
      (h.records_balanced w.moving t X h₁.le hz')
  intro v k
  have hh : (Readout.reference h.data).ω (-k) = (Readout.reference h.data).ω k :=
    LoopReflection.even_matrix h.data.G k
  rw [Cubic.coeff,Cubic.coeff,multiplier,multiplier,hh]
open Cubic.Feed.Scalar (MassRates SafeFollowing Comparison SafeBackwardMass
  actualAxis mass_fees terminal_price)

include hw in
theorem PathProbes.safe_backward_mass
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
    (hsmall : ‖kinetic x‖ ≤ 1/Tangent.Origin.root N^50)
    (hcost : Cubic.Feed.Scalar.Drift.price ≤ H₀) :
    let t := Tangent.Radii.radius N M θ 0
    let r := Real.log t
    let i := g.grid.firstFace r
    let j := g.grid.firstFace y
    let X := readingVelocity t x.2.1 e
    let V := h.records t X
    Cubic.Feed.Each g.grid.logPoint i j r y (fun n z =>
      |Cubic.Feed.Scalar.mark law₀ (V n z) σ| ≤ 1/H₀^75) →
    SafeFollowing law₀ V (Readout.reference h.data) g.grid.logPoint i j N σ r y →
    Comparison law₀ V g.grid.logPoint i j N σ r y f →
    Cubic.Feed.Each g.grid.logPoint i j r y (fun n z =>
      SafeBackwardMass law₀ (V n z) N σ r y z (actualAxis law₀ V σ n z)) := by
  intro t r i j X V hv₀ hh hcomp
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
    have hv := h.safe_mass_rates hw w.moving t X hl.le hz w.wide hcost hsmall hu' hs
      (hh.directions.small n hn' z hz hu) (hv₀ n hn' z hz hu) (hh.tiers n hn' z hz hu) hdata.pairs
      hdata.center.plain (by rw [← mul_div_assoc,mul_one];exact hdata.center.marked)
    exact ⟨_,_,hv⟩
  exact (hm j ⟨hcomp.index,hk⟩ y q₀.arc ⟨hstart,hy'.le⟩).trans
    (terminal_price w.wide hcut hC' hs.le)
open Cubic.Feed.Scalar (SplitSpeed Comparison)
include hw in
theorem PathProbes.safe_integrated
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
    (hsmall : ‖kinetic x‖ ≤ 1/Tangent.Origin.root N^50) :
    let t := Tangent.Radii.radius N M θ 0
    let r := Real.log t
    let i := g.grid.firstFace r
    let j := g.grid.firstFace y
    let X := readingVelocity t x.2.1 e
    let V := h.records t X
    Cubic.Feed.Scalar.Tilt.Initial law₀ (V i r) N σ (radiusTime r) →
    Cubic.Feed.Each g.grid.logPoint i j r y (fun n z => ‖h.kineticTrace t X n z‖ ≤ σ) →
    Cubic.Feed.Each g.grid.logPoint i j r y (fun n z =>
      |Cubic.Feed.Scalar.mark law₀ (V n z) σ| ≤ 1/H₀^75) →
    Comparison law₀ V g.grid.logPoint i j N σ r y f ∧
      Cubic.Feed.Each g.grid.logPoint i j r y (fun n t' => ∀ k,
        SplitSpeed law₀ (Readout.reference h.data) (V n) N σ r t' k) →
    Cubic.Feed.Scalar.SafeIntegrated law₀ V (Readout.reference h.data) g.grid.logPoint i j N σ r y := by
  intro t r i j X V h₀ hbound hv₀ hcompare
  have hh := d.safe_following hw w p hn hb hi hx q₀ q₁ hstart hy' fr hg' hs hsp he₁ he hlift
    ha hl hc hz hR hN hC hC' hterm hcut htilt hsmall h₀ hbound
  have hg := d.safe_backward_mass hw w p hn hb hi hx q₀ q₁ hstart hy' fr hg' hs hsp he hc
    hR hN hC hC' hterm hcut hsmall hcost hv₀ hh hcompare.1
  exact ⟨hh,hh.tracking hcompare.1 hv₀ hcompare.2,hg,hv₀⟩

end Room
end Gauge
end Critical.Shield.Method.Vary
