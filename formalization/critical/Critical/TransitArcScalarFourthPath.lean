import Critical.TransitArcScalarStage
import Critical.TransitArcScalarRefinedSpeed
import Critical.TransitArcScalarTwice

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcOrderedFourthInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



variable {ι : Type} [Fintype ι] [DecidableEq ι]

include hw in
theorem PathProbes.fourth_tier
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
    (hc : Fintype.card ι = 4) (k l : ι → Grid 4) :
    let t := Tangent.Radii.radius N M θ 0
    let r := Real.log t
    let i := g.grid.firstFace r
    let j := g.grid.firstFace y
    let V := h.records t (readingVelocity t x.2.1 e)
    let H := Tangent.Origin.root N
    let g₀ := 1/Real.sqrt N
    let T := duoScale N σ
    Cubic.Feed.Each g.grid.logPoint i j r y (Cubic.Ordered.Fourth law₀ V k l H g₀ T r) := by
  intro t r i j V H g₀ T
  have hp := zero_lt_one.trans p.positive
  have hh : 1 ≤ Tangent.Origin.root N := by linarith only [hN.2.1]
  have hg₀ : 0 < g₀ := by unfold g₀;positivity
  have hg₁ : g₀ ≤ 1 := (one_div_le_one_div_of_le zero_lt_one
    (Real.one_le_sqrt.mpr hN.1)).trans (by norm_num)
  have he : 0 < T := by unfold T duoScale;positivity
  have hcount : ((Finset.Ico i j).card:ℝ) ≤ N^2/8 := by
    rw [Nat.card_Ico]
    have h₀ := (Nat.cast_le.mpr ((Nat.sub_le j i).trans q₀.bound)).trans g.grid.count
    refine h₀.trans ?_
    linarith only [mul_le_mul_of_nonneg_right hc₀ g.pos.le,
      mul_le_mul_of_nonneg_left p.high hp.le,sq_nonneg N]
  obtain ⟨hl,hr⟩ := htiny.fees hN hs.le hcount (le_refl 5)
  obtain ⟨ha,_⟩ := d.higher hw p hn hb hi hx hlift hm hN hs.le q₀ q₁ hstart hy'
    (by omega : Fintype.card ι ≤ 5) k l
  obtain ⟨h₁,h₂⟩ := d.ordered_jumps p hn hb hi hx hj fr hg' hs.le hsp q₀ q₁ hstart hy'
    (by omega : 1 ≤ Fintype.card ι) (by omega : Fintype.card ι ≤ 5) k l
  refine Cubic.Ordered.twice k l hh hg₀ he hc hg₁ g.grid.logPoint_mono
    (g.scheduled p hb (Nat.zero_le _)).arc ha ?_ h₁ h₂ hl hr
  intro n hₙ z hz hu
  let X := readingVelocity t x.2.1 e
  have h₃ : -M ≤ r := duo_start p hn
  have hk : j ≤ g.grid.firstFace (endTime) := g.grid.first_le (hy'.le.trans q₁.arc.2)
  obtain ⟨h₄,_⟩ := duo_face g h₃ (hstart.trans_lt hy') (hₙ.2.trans hk)
  have ht := d.tiers hw p hn hb hi hx hlift hm hN hs q₀ q₁ hstart hy'
    htiny hc₀ hj fr hg' hsp n hₙ z hz hu
  exact (h.active h₄.le hz).refined_speed (v:=(forward t x.2.1 X).2.1)
    (h.safe_meas h₄.le) (h.finite_jet hw h₄.le (forward t x.2.1 X)) ht hc hN.2.1 hN.2.2
    hg₀.le he.le (h.records_frequency hm t X h₄.le hz) k l

end Room
end Gauge
end Critical.Shield.Method.Vary
