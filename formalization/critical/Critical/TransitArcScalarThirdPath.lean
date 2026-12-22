import Critical.TransitArcScalarFourthPath
import Critical.TransitArcScalarThirdSpeed

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcOrderedThirdInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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




open Cubic.Feed.Scalar (ThirdSpeed cycles_actual third_speed)

include hw in
theorem PathProbes.third_speed
    (d : h.PathProbes e (Tangent.Radii.radius N M θ 0) N σ f d₀)
    (p : Fit N M θ) (hn : 100 ≤ Real.log N) (hb : β ≤ 1/100000000)
    (hi : MeanPath.Interior (g.sample x) P R u) (hx : Trajectory.Body.Safe β J M x)
    (hlift : CrudeLift W φ m B J R f d₀ N) (hm : MovingProbes m)
    (hN : Wide N) (hs : 0 < σ) (q₀ : g.Shot y) (q₁ : g.Shot (endTime))
    (hstart : Real.log (Tangent.Radii.radius N M θ 0) ≤ y) (hy' : y < endTime)
    (htiny : Tiny f N) (hc₀ : 32*q.setup.loss.K ≤ N)
    (hj : RawTurns W φ m B J R f d₀ d₀ N)
    (fr : g.FreeLevel x) (hg' : ‖x.2.1‖ ≤ 1)
    (hsp : ‖((0:ℝ),e,(0:State))‖ ≤ Real.exp (7*M)*σ)
    (k l j₀ : Grid 4) :
    let t := Tangent.Radii.radius N M θ 0
    let r := Real.log t
    let i := g.grid.firstFace r
    let j := g.grid.firstFace y
    let V := h.records t (readingVelocity t x.2.1 e)
    let H := Tangent.Origin.root N
    let g₀ := 1/Real.sqrt N
    let T := duoScale N σ
    Cubic.Feed.Each g.grid.logPoint i j r y (fun n z =>
      ThirdSpeed law₀ (Readout.reference h.data) (V n) H g₀ T r z k l j₀) := by
  intro t r i j V H g₀ T
  have hp := zero_lt_one.trans p.positive
  have hh : 0 < Tangent.Origin.root N := by linarith only [hN.2.1]
  have hg₀ : 0 < g₀ := by unfold g₀;positivity
  have he : 0 < T := by unfold T duoScale;positivity
  intro n hₙ z hz hu
  let X := readingVelocity t x.2.1 e
  have h₃ : -M ≤ r := duo_start p hn
  have hk : j ≤ g.grid.firstFace (endTime) := g.grid.first_le (hy'.le.trans q₁.arc.2)
  obtain ⟨h₄,_⟩ := duo_face g h₃ (hstart.trans_lt hy') (hₙ.2.trans hk)
  have hc (p₁ p₂ p₃ p₄ : Grid 4) :=
    d.fourth_tier hw p hn hb hi hx hlift hm hN hs q₀ q₁ hstart hy' htiny hc₀ hj fr hg' hsp
      (show Fintype.card (Fin 4) = 4 from Fintype.card_fin 4)
      ![p₁,p₂,p₃,p₄] ![p₂,p₃,p₄,p₁] n hₙ z hz hu
  obtain ⟨hl,hr⟩ := cycles_actual k l j₀ (v:=(forward t x.2.1 X).2.1)
    (h.active h₄.le hz) (h.safe_meas h₄.le) (h.finite_jet hw h₄.le (forward t x.2.1 X))
  exact Cubic.Feed.Scalar.third_speed k l j₀ hh.le hg₀.le he.le
    (h.records_balanced hm t X h₄.le hz) hc hl hr

end Room
end Gauge
end Critical.Shield.Method.Vary
