import Critical.TransitArcScalarThirdInitial
import Critical.TransitArcScalarThirdChanges

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcStartPhysicalThirdInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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




open Cubic.Feed (triangle variation)
open Cubic.Feed.Scalar (SplitSpeed ThirdChanges third_changes ordinary_initial)

theorem PathProbes.third_terms (w : ThirdWindows W φ m B J R f d₀ N)
    (p : Fit N M θ) (hi : MeanPath.Interior (g.sample (b r)) P R u)
    (hx : Trajectory.Body.Safe β J M (b r)) (fr : g.FreeLevel (b r))
    (hs : 0 < σ) (hL : ‖L‖ ≤ 1) (hl : |σ⁻¹*l| ≤ 800/Real.sqrt N)
    (hm : cellMassSpeed M N J σ b r) (hj : J ≤ Tangent.Origin.root N)
    (hn : 100 ≤ Real.log N) (hb : β ≤ 1/100000000)
    (q₀ : g.Shot y) (q₁ : g.Shot (endTime))
    (hstart : Real.log (Tangent.Radii.radius N M θ 0) ≤ y) (hy' : y < endTime)
    (hg' : ‖(b r).2.1‖ ≤ 1)
    (hsp : ‖((0:ℝ),arcDirection b r l (σ • L),(0:State))‖ ≤ Real.exp (7*M)*σ)
    (d : fr.around.self_of_nhds.PathProbes (arcDirection b r l (σ • L))
      (Tangent.Radii.radius N M θ 0) N σ f d₀) :
    let h := fr.around.self_of_nhds
    let t := Tangent.Radii.radius N M θ 0
    let z := Real.log t
    let i := g.grid.firstFace z
    let j := g.grid.firstFace y
    let X := readingVelocity t (b r).2.1 (arcDirection b r l (σ • L))
    let V := h.records t X
    Cubic.Price (radiusTime z) (1/Tangent.Origin.root N^149) (triangle law₀ (V i z) 0 0) ∧
    Cubic.Price (radiusTime z) (σ/Tangent.Origin.root N^147) (variation law₀ (V i z) 0 0) ∧
    ∀ k, ThirdChanges law₀ V g.grid.logPoint i j (fun _ => Real.exp (-f*N/64))
      (fun _ => Real.exp (-f*N/64)*σ) k ∧
      Cubic.Feed.Each g.grid.logPoint i j z y (fun n t' =>
        SplitSpeed law₀ (Readout.reference h.data) (V n) N σ z t' k) := by
  intro h t z i j X V
  have hc : Fintype.card (Fin 3) ≤ 5 := by decide
  obtain ⟨ha,_⟩ := d.higher fr.around p hn hb hi hx w.lift w.moving w.wide hs.le
    q₀ q₁ hstart hy' hc (fun _ => 0) (fun _ => 0)
  refine ⟨ordinary_initial w.wide ha,w.initial p hi hx fr hs hL hl hm hj,?_⟩
  intro k
  obtain ⟨h₁,h₂⟩ := d.ordered_jumps p hn hb hi hx w.turns fr hg' hs.le hsp q₀ q₁
    hstart hy' (by decide : 1 ≤ Fintype.card (Fin 3)) hc ![0,0,k] ![0,k,0]
  refine ⟨third_changes k (fun _ => (Real.exp_pos _).le)
    (fun _ => mul_nonneg (Real.exp_pos _).le hs.le) h₁ h₂,?_⟩
  intro n hn' t' ht' hu
  have he := d.third_speed fr.around p hn hb hi hx w.lift w.moving w.wide hs q₀ q₁
    hstart hy' w.tiny w.count w.turns fr hg' hsp 0 0 k n hn' t' ht' hu
  exact he.split k w.wide hs.le

end Room
end Gauge
end Critical.Shield.Method.Vary
