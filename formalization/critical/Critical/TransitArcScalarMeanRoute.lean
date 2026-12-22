import Critical.TransitArcScalarMeanSlice
import Critical.TransitArcScalarMeanSpeed
import Critical.SpatialRestartMeanSpec
import Critical.TransitArcScalarMeanMoves
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcMeanTravelInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Cubic.Feed.Scalar (MeanTravel RealMean real_mean MeanColumn MeanSpeed real_turn)

include hw in
theorem PathProbes.mean_travel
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
    (ha : TurnPrices W φ m B J R f d₀ N) (hl : TurnLaw W φ m B f d₀ M) :
    let t := Tangent.Radii.radius N M θ 0
    let r := Real.log t
    let i := g.grid.firstFace r
    let j := g.grid.firstFace y
    let X := readingVelocity t x.2.1 e
    let V := h.records t X
    MeanTravel (fun n z => Cubic.paired law₀ (V n z))
      (fun n z => Cubic.force law₀ (Readout.reference h.data) z (V n z))
      g.grid.logPoint i j N σ r y f := by
  intro t r i j X V
  have ht := d.tiers hw p hn hb hi hx w.lift w.moving w.wide hs q₀ q₁ hstart hy'
    w.tiny w.count w.turns fr hg' hsp
  obtain ⟨hc,htotal⟩ := d.mean_moves hw p hn hb hi hx hs hy' q₀ w.wide ha hl fr hg' hsp q₁
  have hz : -M ≤ r := duo_start p hn
  have hg : 0 < x.2.1 := h.data.g_positive.trans_eq (values h.pos x h.inside).2.1
  have hv : forward t x.2.1 X = (0,e,0) := reading_forward (p.pos (Nat.zero_le _)) hg e
  have hk : j ≤ g.grid.firstFace (endTime) := g.grid.first_le (hy'.le.trans q₁.arc.2)
  have hrm (n) (hn' : n ≤ j) (z) (hz' : z ∈ g.grid.arc n) : RealMean law₀ (V n z) := by
    obtain ⟨hl',_⟩ := duo_face g hz (hstart.trans_lt hy') (hn'.trans hk)
    exact real_mean (h.records_real hw hl'.le t X z) (LoopReflection.real_tangent h hw hl'.le hz' t X)
  have hsmall := (w.wide.reach_one (Alarm.Mass.pos y) ((he₁.small y hy'.le).trans
    (one_div_le_one_div_of_le (zero_lt_one.trans p.positive) p.low))).2
  have hall : Cubic.Feed.Each g.grid.logPoint i j r y (fun n z =>
      MeanColumn (Cubic.paired law₀ (V n z)) (radiusTime z) N σ ∧
      MeanSpeed (fun v => Cubic.paired law₀ (V n v))
        (fun v => Cubic.force law₀ (Readout.reference h.data) v (V n v)) N σ z) := by
    intro n hn' z hz' hu
    obtain ⟨hl',_⟩ := duo_face g hz (hstart.trans_lt hy') (hn'.2.trans hk)
    have hd : h.DuoProbe hl'.le hz' (forward t x.2.1 X) N σ f d₀ := by
      rw [hv]
      exact d.1 n ⟨hn'.1,hn'.2.trans hk⟩ hl' hz' ⟨hu.1,hu.2.trans_lt hy'⟩
    have hp := he p hi hx h hw hs.le t X hl' hz' (hz.trans hu.1) (hu.2.trans_lt hy') hd
    have hm := hlift p hi hx h hw hs.le t X hl' hz' (hz.trans hu.1) (hu.2.trans_lt hy') hd
    have hsm := (Cubic.Feed.Scalar.earlier_radius hu.2).trans hsmall
    exact ⟨(hrm n hn'.2 z hz').column (ht n hn' z hz' hu) (hp.mean_cap hsm w.wide hs.le) hm,
      h.mean_speed hw w.moving t X hl'.le hz' hp hsm w.wide hs.le⟩
  refine ⟨w.wide,hs.le,w.tiny,hc,g.grid.logPoint_mono,hsmall.trans (by norm_num),
    (g.scheduled p hb (Nat.zero_le _)).arc,fun n hₙ z h₀ h₁ => (hall n hₙ z h₀ h₁).1,
    fun n hₙ z h₀ h₁ => (hall n hₙ z h₀ h₁).2,htotal,?_⟩
  intro n hn'
  have hn₀ := Finset.mem_Ico.mp hn'
  refine real_turn (hrm n hn₀.2.le _ (g.grid.arc_right n))
    (hrm (n+1) hn₀.2 _ (g.grid.arc_left _)) ?_
  intro k
  exact (d.ordered_jumps p hn hb hi hx w.turns fr hg' hs.le hsp q₀ q₁ hstart hy'
    (by decide : 1 ≤ Fintype.card (Fin 1)) (by decide) (fun _ => k) (fun _ => k)).2 n hn'

end Room
end Gauge
end Critical.Shield.Method.Vary
