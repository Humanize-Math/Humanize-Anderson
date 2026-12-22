import Critical.TransitArcScalarPathDiagrams
import Critical.TransitArcScalarReadings
import Critical.TransitArcLoopReality

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcReadTermsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Cubic.Feed.Scalar (Comparison Size NearHeat)


open Cubic.Feed.Scalar (Products Controlled)

theorem PathProbes.of_readings (w : ThirdWindows W φ m B J R f d₀ N)
    (p : Fit N M θ) (hi : MeanPath.Interior (g.sample (b r)) P R u)
    (hx : Trajectory.Body.Safe β J M (b r)) (fr : g.FreeLevel (b r))
    (hs : 0 < σ) (hL : ‖L‖ ≤ 1) (hl : |σ⁻¹*l| ≤ 800/Real.sqrt N)
    (hm : cellMassSpeed M N J σ b r) (hj : J ≤ Tangent.Origin.root N)
    (hn : 100 ≤ Real.log N) (hb : β ≤ 1/100000000)
    (q₀ : g.Shot y) (q₁ : g.Shot (endTime))
    (hstart : Real.log (Tangent.Radii.radius N M θ 0) ≤ y) (hy' : y < endTime)
    (hg' : ‖(b r).2.1‖ ≤ 1)
    (hsp : ‖((0:ℝ),arcDirection b r l (σ • L),(0:State))‖ ≤ Real.exp (7*M)*σ)
    (hy : y ≤ -(2*β)*M) (he₁ : Cubic.Feed.Early β M)
    (ha : TurnPrices W φ m B J R f d₀ N)
    (hu : TurnLaw W φ m B f d₀ M) (hf : 0 < f)
    (he : EvidenceLift W φ m B J R f d₀ N)
    (hsmall : ‖kinetic (b r)‖ ≤ Tangent.Origin.root N/N)
    (d : fr.around.self_of_nhds.PathProbes (arcDirection b r l (σ • L))
      (Tangent.Radii.radius N M θ 0) N σ f d₀) :
    let h := fr.around.self_of_nhds
    let t := Tangent.Radii.radius N M θ 0
    let z := Real.log t
    let i := g.grid.firstFace z
    let j := g.grid.firstFace y
    let X := readingVelocity t (b r).2.1 (arcDirection b r l (σ • L))
    let V := h.records t X
    Cubic.Feed.Each g.grid.logPoint i j z y (fun n t' =>
      Cubic.Feed.Scalar.Readings law₀ (Readout.reference h.data) (V n t') N σ z t' L) →
    h.ScalarDiagrams (arcDirection b r l (σ • L)) L t y N σ := by
  intro h t z i j X V h₀
  have ht := d.tiers fr.around p hn hb hi hx w.lift w.moving w.wide hs q₀ q₁ hstart hy'
    w.tiny w.count w.turns fr hg' hsp
  have hg := near_heat h w.wide hsmall
  have hz : -M ≤ z := duo_start p hn
  have hk : j ≤ g.grid.firstFace (endTime) := g.grid.first_le (hy'.le.trans q₁.arc.2)
  apply d.diagrams w p hi hx fr hs hL hl hm hj hn hb q₀ q₁ hstart hy'
    hg' hsp hy he₁ ha hu hf he hsmall
  intro n hn' v hv hw
  obtain ⟨hl',_⟩ := duo_face g hz (hstart.trans_lt hy') (hn'.2.trans hk)
  have hc : ∀ k, Cubic.coeff (Readout.reference h.data) v (-k) =
      Cubic.coeff (Readout.reference h.data) v k := by
    intro k
    have hh : (Readout.reference h.data).ω (-k) = (Readout.reference h.data).ω k :=
      LoopReflection.even_matrix h.data.G k
    rw [Cubic.coeff,Cubic.coeff,multiplier,multiplier,hh]
  have hv₀ := (he₁.small v (by linarith only [hw.2,hy,mul_pos q.beta g.pos])).trans
    (one_div_le_one_div_of_le (zero_lt_one.trans_le w.wide.1) p.low)
  have hp := h₀ n hn' v hv hw
  have ho : Cubic.Feed.Loops law₀ (Readout.reference h.data) v (V n) :=
    Cubic.Feed.loops_of_active (h.active hl'.le hv) (h.safe_meas hl'.le)
      (h.finite_jet fr.around hl'.le (forward t (b r).2.1 X))
      (h.records_balanced w.moving t X hl'.le hv)
  exact ⟨hp.1,hp.control w.wide hs hw.1 hL hv₀ hg hc (ht n hn' v hv hw) ho⟩

end Room
end Gauge
end Critical.Shield.Method.Vary
