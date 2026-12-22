import Critical.TransitArcScalarSwitch
import Critical.TransitArcScalarRates
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcScalarPathInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 550000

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

local notation "endTime" => -β*M


variable [StandardBorelSpace Ω] [Nonempty Ω]
attribute [local instance] dual
variable {f d₀ : ℝ} {e : State}



open Cubic.Feed (packet limitAt contrastPath relativeJumps Wide)
local notation "dir" => TwoLoop.Return.Difference.direction


open Cubic.Feed (cubicGap)

variable {h}


def scalarValue (h : g.Room (-M,x,0)) (e : State) (s₀ N σ c d : ℝ) (u : ℝ) :=
  let V := h.records s₀ (readingVelocity s₀ x.2.1 e) (g.grid.firstFace u) u
  Cubic.Feed.Scalar.clock N c d (Cubic.Feed.Scalar.base law₀ V) (Cubic.Feed.Scalar.mark law₀ V σ)

def ScalarInputs (h : g.Room (-M,x,0)) (e : State) (s₀ y N σ c d : ℝ) : Prop :=
  let r := Real.log s₀
  let V := h.records s₀ (readingVelocity s₀ x.2.1 e)
  |h.scalarValue e s₀ N σ c d r| ≤ 2 ∧
  ∃ K : ℝ, 2*K^5 ≤ Tangent.Origin.root N^2 ∧ K ≤ Tangent.Origin.root N^75 ∧
    Cubic.Feed.Each g.grid.logPoint (g.grid.firstFace r) (g.grid.firstFace y) r y (fun n z =>
      Cubic.Feed.Scalar.Range K N c d (Cubic.Feed.Scalar.base law₀ (V n z)) ∧
      Cubic.Feed.Scalar.Errors law₀ (Readout.reference h.data) (V n z) σ N c d r z)

variable {c₀ d₁ : ℝ}

include hw in
theorem PathProbes.scalar
    (d : h.PathProbes e (Tangent.Radii.radius N M θ 0) N σ f d₀)
    (p : Fit N M θ) (hn : 100 ≤ Real.log N) (hb : β ≤ 1/100000000)
    (hi : MeanPath.Interior (g.sample x) P R u) (hx : Trajectory.Body.Safe β J M x)
    (hs : 0 < σ)
    (hy : y ≤ -(2*β)*M) (q₀ : g.Shot y)
    (hn₀ : Wide N) (ha : TurnPrices W φ m B J R f d₀ N)
    (hl : TurnLaw W φ m B f d₀ M) (fr : g.FreeLevel x) (hf : 0 < f)
    (hg' : ‖x.2.1‖ ≤ 1) (hsp : ‖((0:ℝ),e,(0:State))‖ ≤ Real.exp (7*M)*σ)
    (he₁ : Cubic.Feed.Early β M) (q₁ : g.Shot (endTime))
    (he : EvidenceLift W φ m B J R f d₀ N) (hm : MovingProbes m)
    (hy₀ : -M/100 ≤ y) (hd : δ < 1/200)
    (hi₀ : h.ScalarInputs e (Tangent.Radii.radius N M θ 0) y N σ c₀ d₁) :
    let t := Tangent.Radii.radius N M θ 0
    |h.scalarValue e t N σ c₀ d₁ y - h.scalarValue e t N σ c₀ d₁ (Real.log t)| ≤
      N^(-(2*δ))/64 := by
  intro t
  let X := readingVelocity t x.2.1 e
  have hr : -M ≤ Real.log t := duo_start p hn
  have ht : Real.log t < endTime := (first_early p).trans_lt
    (by linarith only [mul_le_mul_of_nonneg_right hb g.pos.le,g.pos])
  have hg : 0 < x.2.1 := h.data.g_positive.trans_eq (values h.pos x h.inside).2.1
  have hv : forward t x.2.1 X = (0,e,0) := reading_forward (p.pos (Nat.zero_le _)) hg e
  let r := Real.log t

  have hy' : y < endTime := hy.trans_lt (mul_lt_mul_of_pos_right
    (by linarith only [q.beta]) g.pos)
  have hk := g.grid.first_le (hy'.le.trans q₁.arc.2)
  have hstart : r ≤ y := (first_early p).trans hy₀
  let i := g.grid.firstFace r
  let j := g.grid.firstFace y
  let V := h.records t X
  let b₁ n z := Cubic.Feed.Scalar.base law₀ (V n z)
  let v₁ n z := Cubic.Feed.Scalar.mark law₀ (V n z) σ
  obtain ⟨h₀,k₁,hk₁,hk₂,ha₀⟩ := hi₀
  have hm₀ := g.grid.logPoint_mono
  have hp := (g.scheduled p hb (Nat.zero_le _)).arc
  have hij := g.grid.first_le (hstart.trans q₀.arc.2)
  have he' : Cubic.Feed.Each g.grid.logPoint i j r y (fun n z =>
      Cubic.Feed.Scalar.Riccati k₁ N c₀ d₁ r (b₁ n) (v₁ n) z ∧
      |v₁ n z| ≤ 1/Tangent.Origin.root N^25) := by
    intro n hₙ z hz hu
    have hc := hₙ.2.trans hk
    obtain ⟨hl,_⟩ := duo_face g hr ht hc
    have hw₁ : z ∈ Ico r (endTime) := ⟨hu.1,hu.2.trans_lt hy'⟩
    have hu₀ : h.DuoProbe hl.le hz (forward t x.2.1 X) N σ f d₀ := by
      rw [hv]
      exact d.1 n ⟨hₙ.1,hc⟩ hl hz hw₁
    obtain ⟨U,hU,hV,hC,_⟩ := he p hi hx h hw hs.le t X hl hz (hr.trans hu.1) hw₁.2 hu₀
    have hs₀ : Cubic.Feed.Loops law₀ (Readout.reference h.data) z (V n) :=
      Cubic.Feed.loops_of_active (h.active hl.le hz) (h.safe_meas hl.le)
        (h.finite_jet hw hl.le (forward t x.2.1 X)) (h.records_balanced hm t X hl.le hz)
    obtain ⟨hx₀,he₀⟩ := ha₀ n hₙ z hz hu
    exact ⟨Cubic.Feed.Scalar.riccati hs₀ hx₀ he₀,Cubic.Feed.Scalar.small hC hU hV hn₀ hs⟩
  have hu₀ : y ≤ 0 := hy'.le.trans (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr q.beta.le) g.pos.le)
  have hr₀ : -3*N ≤ r := by linarith only [hr,p.high,g.pos]
  obtain ⟨hc,hch⟩ := d.changes hw p hn hb hi hx hs hy q₀ hn₀ ha hl fr hf hg' hsp he₁ q₁
  refine Cubic.Feed.Scalar.advance (B:=b₁) (V:=v₁) (d:=c₀) (e:=d₁)
    hm₀ hp q₀.arc hij hstart hn₀ hk₁ hd hr₀ hu₀ h₀
    (fun n hₙ z hz hu => (he' n hₙ z hz hu).1) ?_
  refine Cubic.Feed.Scalar.charges hm₀ hp q₀.arc hn₀ hk₂ hc ?_ hch
  intro n hₙ z hz hu
  obtain ⟨hh,ht₀⟩ := he' n hₙ z hz hu
  exact ⟨hh.1,ht₀⟩

end Room
end Gauge
end Critical.Shield.Method.Vary
