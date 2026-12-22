import Critical.TransitArcScalarHigher
import Critical.TransitArcScalarTiny

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcHigherInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable {h} {e : State}
local notation "endTime" => -β*M


open Cubic.Ordered (Jumps Tiny basic marked Improved)

include hw in
theorem PathProbes.improve
    (d : h.PathProbes e (Tangent.Radii.radius N M θ 0) N σ f d₀)
    (p : Fit N M θ) (hn : 100 ≤ Real.log N) (hb : β ≤ 1/100000000)
    (hi : MeanPath.Interior (g.sample x) P R u) (hx : Trajectory.Body.Safe β J M x)
    (hlift : CrudeLift W φ m B J R f d₀ N) (hm : MovingProbes m)
    (hN : Wide N) (hs : 0 < σ) (q₀ : g.Shot y) (q₁ : g.Shot (endTime))
    (hstart : Real.log (Tangent.Radii.radius N M θ 0) ≤ y) (hy' : y < endTime)
    (htiny : Tiny f N) (hc₀ : 32*q.setup.loss.K ≤ N)
    (hc₁ : 3 ≤ Fintype.card ι) (hc : Fintype.card ι ≤ 5) (k l : ι → Grid 4) :
    let t := Tangent.Radii.radius N M θ 0
    let r := Real.log t
    let i := g.grid.firstFace r
    let j := g.grid.firstFace y
    let V := h.records t (readingVelocity t x.2.1 e)
    let H := Tangent.Origin.root N
    let g₀ := 1/Real.sqrt N
    let T := duoScale N σ
    Jumps k l g.grid.logPoint (Cubic.Ordered.basic law₀ V k l) i j (fun _ => Real.exp (-f*N/64)) →
    Jumps k l g.grid.logPoint (Cubic.Ordered.marked law₀ V k l) i j (fun _ => Real.exp (-f*N/64)*σ) →
    Cubic.Feed.Each g.grid.logPoint i j r y (Improved law₀ V k l H g₀ T r) := by
  intro t r i j V H g₀ T h₁ h₂
  have hp := zero_lt_one.trans p.positive
  have hh : 0 < Tangent.Origin.root N := by linarith only [hN.2.1]
  have hcount : ((Finset.Ico i j).card:ℝ) ≤ N^2/8 := by
    rw [Nat.card_Ico]
    have h₀ := (Nat.cast_le.mpr ((Nat.sub_le j i).trans q₀.bound)).trans g.grid.count
    refine h₀.trans ?_
    linarith only [mul_le_mul_of_nonneg_right hc₀ g.pos.le,
      mul_le_mul_of_nonneg_left p.high hp.le,sq_nonneg N]
  obtain ⟨hl,hr⟩ := htiny.fees hN hs.le hcount hc
  obtain ⟨ha,hd⟩ := d.higher hw p hn hb hi hx hlift hm hN hs.le q₀ q₁ hstart hy' hc k l
  exact Cubic.Ordered.improve k l hh (by positivity) (by unfold T duoScale;positivity)
    hc₁ hc g.grid.logPoint_mono (g.scheduled p hb (Nat.zero_le _)).arc ha hd h₁ h₂ hl hr

end Room
end Gauge
end Critical.Shield.Method.Vary
