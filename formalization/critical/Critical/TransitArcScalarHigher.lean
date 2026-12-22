import Critical.TransitArcScalarProbeSpeed
import Critical.TransitArcScalarImprove
import Critical.TransitArcTurnRun

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcOrderedStepsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

include hw in
theorem PathProbes.higher
    (d : h.PathProbes e (Tangent.Radii.radius N M θ 0) N σ f d₀)
    (p : Fit N M θ) (hn : 100 ≤ Real.log N) (hb : β ≤ 1/100000000)
    (hi : MeanPath.Interior (g.sample x) P R u) (hx : Trajectory.Body.Safe β J M x)
    (hlift : CrudeLift W φ m B J R f d₀ N) (hm : MovingProbes m)
    (hN : Wide N) (hs : 0 ≤ σ) (q₀ : g.Shot y) (q₁ : g.Shot (endTime))
    (hstart : Real.log (Tangent.Radii.radius N M θ 0) ≤ y) (hy' : y < endTime)
    (hc : Fintype.card ι ≤ 5) (k l : ι → Grid 4) :
    let t := Tangent.Radii.radius N M θ 0
    let r := Real.log t
    let i := g.grid.firstFace r
    let j := g.grid.firstFace y
    let V := h.records t (readingVelocity t x.2.1 e)
    let H := Tangent.Origin.root N
    let g₀ := 1/Real.sqrt N
    let T := duoScale N σ
    Cubic.Ordered.crude law₀ (V i r) (radiusTime r) H g₀ T ∧
      Cubic.Feed.Each g.grid.logPoint i j r y (Cubic.Ordered.Speeds law₀ V k l H g₀ T) := by
  intro t r i j V H g₀ T
  let X := readingVelocity t x.2.1 e
  have hr : -M ≤ r := duo_start p hn
  have ht : r < endTime := hstart.trans_lt hy'
  have hg : 0 < x.2.1 := h.data.g_positive.trans_eq (values h.pos x h.inside).2.1
  have hv : forward t x.2.1 X = (0,e,0) := reading_forward (p.pos (Nat.zero_le _)) hg e
  have hk : j ≤ g.grid.firstFace (endTime) := g.grid.first_le (hy'.le.trans q₁.arc.2)
  have hij : i ≤ j := g.grid.first_le (hstart.trans q₀.arc.2)
  have hp := (g.scheduled p hb (Nat.zero_le _)).arc
  constructor
  · obtain ⟨hl,_⟩ := duo_face g hr ht (hij.trans hk)
    refine hlift p hi hx h hw hs t X hl hp hr ht ?_
    rw [hv]
    exact d.1 i ⟨le_rfl,hij.trans hk⟩ hl hp ⟨le_rfl,ht⟩
  intro n hₙ z hz hu
  obtain ⟨hl,_⟩ := duo_face g hr ht (hₙ.2.trans hk)
  have hu₀ : h.DuoProbe hl.le hz (forward t x.2.1 X) N σ f d₀ := by
    rw [hv]
    exact d.1 n ⟨hₙ.1,hₙ.2.trans hk⟩ hl hz ⟨hu.1,hu.2.trans_lt hy'⟩
  exact h.speed_of_probe hw hlift hm p hi hx hN hs t X hl hz (hr.trans hu.1)
    (hu.2.trans_lt hy') hu₀ hc k l

end Room
end Gauge
end Critical.Shield.Method.Vary
