import Critical.TransitArcScalarTiers
import Critical.TransitArcScalarOrderedJumps

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcOrderedStageInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


variable {h} {e : State}
local notation "endTime" => -β*M


open Cubic.Ordered (Jumps Tiny basic marked Improved)


include hw in
theorem PathProbes.tiers
    (d : h.PathProbes e (Tangent.Radii.radius N M θ 0) N σ f d₀)
    (p : Fit N M θ) (hn : 100 ≤ Real.log N) (hb : β ≤ 1/100000000)
    (hi : MeanPath.Interior (g.sample x) P R u) (hx : Trajectory.Body.Safe β J M x)
    (hlift : CrudeLift W φ m B J R f d₀ N) (hm : MovingProbes m)
    (hN : Wide N) (hs : 0 < σ) (q₀ : g.Shot y) (q₁ : g.Shot (endTime))
    (hstart : Real.log (Tangent.Radii.radius N M θ 0) ≤ y) (hy' : y < endTime)
    (htiny : Tiny f N) (hc₀ : 32*q.setup.loss.K ≤ N)
    (hj : RawTurns W φ m B J R f d₀ d₀ N)
    (fr : g.FreeLevel x) (hg' : ‖x.2.1‖ ≤ 1)
    (hsp : ‖((0:ℝ),e,(0:State))‖ ≤ Real.exp (7*M)*σ) :
    let t := Tangent.Radii.radius N M θ 0
    let r := Real.log t
    let i := g.grid.firstFace r
    let j := g.grid.firstFace y
    let V := h.records t (readingVelocity t x.2.1 e)
    let H := Tangent.Origin.root N
    let g₀ := 1/Real.sqrt N
    let T := duoScale N σ
    Cubic.Feed.Each g.grid.logPoint i j r y (fun n z =>
      Cubic.Ordered.tiers law₀ (V n z) H g₀ T r z) := by
  intro t r i j V H g₀ T n hₙ z hz hu
  let X := readingVelocity t x.2.1 e
  have hr : -M ≤ r := duo_start p hn
  have ht : r < endTime := hstart.trans_lt hy'
  have hg : 0 < x.2.1 := h.data.g_positive.trans_eq (values h.pos x h.inside).2.1
  have hv : forward t x.2.1 X = (0,e,0) := reading_forward (p.pos (Nat.zero_le _)) hg e
  have hk : j ≤ g.grid.firstFace (endTime) := g.grid.first_le (hy'.le.trans q₁.arc.2)
  obtain ⟨hl,_⟩ := duo_face g hr ht (hₙ.2.trans hk)
  have hc : h.DuoProbe hl.le hz (forward t x.2.1 X) N σ f d₀ := by
    rw [hv]
    exact d.1 n ⟨hₙ.1,hₙ.2.trans hk⟩ hl hz ⟨hu.1,hu.2.trans_lt hy'⟩
  have ha := hlift p hi hx h hw hs.le t X hl hz (hr.trans hu.1) (hu.2.trans_lt hy') hc
  have hp := zero_lt_one.trans p.positive
  have hh : 0 < Tangent.Origin.root N := by linarith only [hN.2.1]
  refine Cubic.Ordered.sharpen (Y:=V) (j:=n) hh (by unfold g₀;positivity)
    (by unfold T duoScale;positivity) ha ?_
  intro α _ _ h₁ h₂ k l
  obtain ⟨h₃,h₄⟩ := d.ordered_jumps p hn hb hi hx hj fr hg' hs.le hsp q₀ q₁ hstart hy'
    (by omega : 1 ≤ Fintype.card α) h₂ k l
  exact d.improve hw p hn hb hi hx hlift hm hN hs q₀ q₁ hstart hy' htiny hc₀
    h₁ h₂ k l h₃ h₄ n hₙ z hz hu

end Room
end Gauge
end Critical.Shield.Method.Vary
