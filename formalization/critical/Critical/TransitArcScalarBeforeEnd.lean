import Critical.TransitArcScalarPhysicalCompare
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcSwitchLateInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


include hw in
theorem PathProbes.before_end
    (d : h.PathProbes e (Tangent.Radii.radius N M θ 0) N σ f d₀)
    (p : Fit N M θ) (hn : 100 ≤ Real.log N) (hb : β ≤ 1/100000000)
    (hi : MeanPath.Interior (g.sample x) P R u) (hx : Trajectory.Body.Safe β J M x)
    (hs : 0 < σ)
    (hy' : y < endTime) (q₀ : g.Shot y)
    (hn₀ : Wide N) (ha : TurnPrices W φ m B J R f d₀ N)
    (hl : TurnLaw W φ m B f d₀ M) (fr : g.FreeLevel x) (hf : 0 < f)
    (hg' : ‖x.2.1‖ ≤ 1) (hsp : ‖((0:ℝ),e,(0:State))‖ ≤ Real.exp (7*M)*σ)
    (he₁ : Cubic.Feed.Early β M) (q₁ : g.Shot (endTime)) :
    let t := Tangent.Radii.radius N M θ 0
    let V := h.records t (readingVelocity t x.2.1 e)
    let i := g.grid.firstFace (Real.log t)
    let k := g.grid.firstFace y
    ((Finset.Ico i k).card:ℝ) ≤ N^2/8 ∧
      Cubic.Feed.Scalar.Changes g.grid.logPoint i k
        (fun n z => Cubic.Feed.Scalar.base law₀ (V n z))
        (fun n z => Cubic.Feed.Scalar.mark law₀ (V n z) σ) N := by
  dsimp only
  let t := Tangent.Radii.radius N M θ 0
  let X := readingVelocity t x.2.1 e
  have hr : -M ≤ Real.log t := duo_start p hn
  have ht : Real.log t < endTime := (first_early p).trans_lt
    (by linarith only [mul_le_mul_of_nonneg_right hb g.pos.le,g.pos])
  have hg : 0 < x.2.1 := h.data.g_positive.trans_eq (values h.pos x h.inside).2.1
  have hv : forward t x.2.1 X = (0,e,0) := reading_forward (p.pos (Nat.zero_le _)) hg e
  let r := Real.log t

  have hk := g.grid.first_le (hy'.le.trans q₁.arc.2)
  let i := g.grid.firstFace r
  let j := g.grid.firstFace y
  let v := forward t x.2.1 X
  obtain ⟨D,hmatch,_,hprice⟩ := hl
  have hm : ∀ l ∈ Ico i j, ∀ h₀ : l < g.grid.k, h.MatchedSwitch h₀ v σ f D := by
    intro l hl h₀
    unfold v
    rw [hv]
    exact hmatch h h₀ hw hg' hs.le hsp (d.2 l ⟨hl.1,hl.2.trans_le hk⟩ h₀)
  have hc : ((Finset.Ico i j).card:ℝ) ≤ N^2/8 := by
    rw [Nat.card_Ico]
    have h₀ := (Nat.cast_le.mpr ((Nat.sub_le j i).trans q₀.bound)).trans g.grid.count
    refine h₀.trans ?_
    have hN := zero_lt_one.trans p.positive
    linarith only [mul_le_mul_of_nonneg_right ha.2.2.2 g.pos.le,
      mul_le_mul_of_nonneg_left p.high hN.le,sq_nonneg N]
  refine ⟨hc,?_⟩
  intro n hn'
  have hu : n+1 ≤ g.grid.firstFace (endTime) := (show n+1 ≤ j from hn'.2).trans hk
  obtain ⟨hk₀,he₀⟩ := duo_face g hr ht hu
  let z := g.grid.logPoint (n+1)
  have hz : r ≤ z := (g.scheduled p hb (Nat.zero_le _)).arc.2.trans
    (g.grid.logPoint_mono (Nat.succ_le_succ hn'.1))
  have hsmall := (he₁.small z he₀.le).trans
    (one_div_le_one_div_of_le (zero_lt_one.trans p.positive) p.low)
  have hright : n < g.grid.k := Nat.lt_of_succ_lt hk₀
  refine h.scalar_switch hw hi hx fr p hs hn₀ hf ha hprice q₀ hy'.le t X hn'.2 hk₀
    (hm n hn' hright) (hr.trans hz) he₀ (hn₀.reach_one (Alarm.Mass.pos z) hsmall).2 ?_ ?_
  · rw [hv]
    exact d.1 n ⟨hn'.1,(Nat.le_succ n).trans hu⟩ hright (g.grid.arc_right n) ⟨hz,he₀⟩
  rw [hv]
  exact d.1 (n+1) ⟨hn'.1.trans (Nat.le_succ n),hu⟩ hk₀ (g.grid.arc_left (n+1)) ⟨hz,he₀⟩

end Room
end Gauge
end Critical.Shield.Method.Vary
