import Critical.TransitArcScalarVariable
import Critical.TransitArcScalarScale
import Critical.TransitArcScalarRestore
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcScaledPathInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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




theorem PathProbes.scaled_path (w : ThirdWindows W φ m B J R f d₀ N)
    (hk : 1 ≤ K) (p : Fit N M θ) (hi : MeanPath.Interior (g.sample (b r)) P R u)
    (hx : Trajectory.Body.Safe β J M (b r)) (fr : g.FreeLevel (b r))
    (hs : 0 < σ) (hL : ‖L‖ ≤ 1) (hl : |σ⁻¹*l| ≤ 800/Real.sqrt N)
    (hm : cellMassSpeed M N J σ b r) (hj : J ≤ Tangent.Origin.root N)
    (hn : 100 ≤ Real.log N) (hb : β ≤ 1/100000000)
    (q₀ : g.Shot y) (q₁ : g.Shot (endTime))
    (hstart : Real.log (Tangent.Radii.radius N M θ 0) ≤ y) (hy' : y < endTime)
    (hg' : ‖(b r).2.1‖ ≤ 1)
    (hsp : ‖((0:ℝ),arcDirection b r l (σ • L),(0:State))‖ ≤ Real.exp (7*M)*σ)
    (he₁ : Cubic.Feed.Early β M)
    (ha : TurnPrices W φ m B J R f d₀ N)
    (hu : TurnLaw W φ m B f d₀ M) (hf : 0 < f)
    (he : EvidenceLift W φ m B J R f d₀ N)
    (hlift : MeanLift W φ m B J R f d₀ N)
    (hc : BackLaw W φ m B f d₀ M)
    (hz : AllModes W φ m B J R N) (hR : 0 ≤ R) (hN : 320*R ≤ Tangent.Origin.root N)
    (hC : 0 ≤ C) (hC' : C ≤ Tangent.Origin.root N)
    (hterm : g.TerminalControl (b r) (arcDirection b r l (σ • L)) (C*σ))
    (hcut : y ≤ endTime-(3/5)*Real.log N)
    (htilt : TiltLift W φ m B J R f d₀ N)
    (hcost : Cubic.Feed.Scalar.Drift.price ≤ Tangent.Origin.root N)
    (hsmall : ‖kinetic (b r)‖ ≤ Tangent.Origin.root N/N)
    (d : fr.around.self_of_nhds.PathProbes (arcDirection b r l (σ • L))
      (Tangent.Radii.radius N M θ 0) N σ f d₀) :
    let h := fr.around.self_of_nhds
    let t := Tangent.Radii.radius N M θ 0
    let z := Real.log t
    let i := g.grid.firstFace z
    let e := arcDirection b r l (σ • L)
    let X := readingVelocity t (b r).2.1 e
    let V := h.records t X
    Cubic.Feed.Scalar.Tilt.Initial law₀ (V i z) N (K*σ) (radiusTime z) →
    h.TraceBound e t N σ K → h.IntegratedPath e t y N (K*σ) := by
  intro h t z i e X V h₀ hbound
  have hs₀ : σ ≤ K*σ := le_mul_of_one_le_left hs.le hk
  have dd := d.mono (zero_lt_one.trans p.positive) hs₀
  have hd := hsp.trans (mul_le_mul_of_nonneg_left hs₀ (Real.exp_pos _).le)
  have ht := hterm.mono (mul_le_mul_of_nonneg_left hs₀ hC)
  have hcmp := d.scaled_comparison w hk p hi hx fr hs hL hl hm hj hn hb q₀ q₁ hstart hy'
    hg' hsp he₁ ha hu hf he
  refine dd.integrated fr.around w p hn hb hi hx q₀ q₁ hstart hy' fr hg' (hs.trans_le hs₀) hd
    he₁ he hlift ha hu hc hz hR hN hC hC' ht hcut htilt hcost hsmall h₀ ?_ hcmp
  intro n hn' v hv hv'
  exact hbound n ⟨hn'.1,hn'.2.trans (g.grid.first_le (hy'.le.trans q₁.arc.2))⟩ v hv
    ⟨hv'.1,hv'.2.trans hy'.le⟩

end Room
end Gauge
end Critical.Shield.Method.Vary
