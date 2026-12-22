import Critical.TransitArcLoopFirst
import Critical.TransitArcLoopThird
import Critical.TransitArcLoopFold
import Critical.TransitArcLoopFinish
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcLoopJumpInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Cubic.Feed (Low Covariances tangentSize pairSize)
open LinearFlow.Meter (metricSymbol)

local notation "endTime" => -β*M


variable [StandardBorelSpace Ω] [Nonempty Ω]
attribute [local instance] dual
variable {f d₀ : ℝ} {e : State}



open Cubic.Feed (packet limitAt contrastPath relativeJumps Wide)
local notation "dir" => TwoLoop.Return.Difference.direction


open Cubic.Feed (cubicGap)
def JumpControl (μ : Measure (ℕ → Ω)) (a : RealAxis.HeatSymbol) (V : ℕ → ℝ → Cubic.Channels (ℕ → Ω))
    (Y : ℕ → ℝ → Coordinates.Kinetic) (tick : ℕ → ℝ) (i j : ℕ) (r N σ : ℝ) : Prop :=
  (∀ p q : Fin 4, ∀ l, relativeJumps tick (contrastPath μ a V Y (dir p q) l) i j
    (fun u => limitAt N (packet N σ) r u l) ≤ 1/4) ∧
  Cubic.Feed.thirdTurns μ V tick i j r N σ

def JumpTests (h : g.Room (-M,x,0)) (e : State) (s₀ y N σ f d₀ : ℝ) :=
  let r := Real.log s₀
  let X := readingVelocity s₀ x.2.1 e
  (∀ n ∈ Icc (g.grid.firstFace r) (g.grid.firstFace (endTime)), ∀ (hn : n < g.grid.k)
    {t : ℝ} (ht : t ∈ g.grid.arc n), t ∈ Ico r (endTime) →
      h.DuoProbe hn.le ht (0,e,0) N σ f d₀) ∧
  JumpControl law₀ (Readout.reference h.data) (h.records s₀ X)
    (h.kineticTrace s₀ X) g.grid.logPoint
    (g.grid.firstFace r) (g.grid.firstFace y) r N σ

variable {h}

include hw in
theorem JumpTests.third
    (d : h.JumpTests e (Tangent.Radii.radius N M θ 0) y N σ f d₀)
    (p : Fit N M θ) (hn : 100 ≤ Real.log N) (hb : β ≤ 1/100000000)
    (hi : MeanPath.Interior (g.sample x) P R u) (hx : Trajectory.Body.Safe β J M x)
    (he : EvidenceLift W φ m B J R f d₀ N) (hs : 0 < σ)
    (hy : y ≤ -(2*β)*M) (q₀ : g.Shot y)
    (hn₀ : Wide N) (hf : FoldLift W φ m B J R f d₀ N)
    (hm : MovingProbes m) (he₁ : Cubic.Feed.Early β M) (hy₀ : -M/100 ≤ y) (q₁ : g.Shot (endTime)) :
    h.ThirdTests e (Tangent.Radii.radius N M θ 0) y N σ f d₀ := by
  let t := Tangent.Radii.radius N M θ 0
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
  have he' : Cubic.Feed.Each g.grid.logPoint i j r y (fun n z =>
      Evidence law₀ (V n z) (radiusTime z) N σ ∧ FoldData law₀ (V n z) (radiusTime z) N σ) := by
    intro n hn' z hz hu
    have hc := hn'.2.trans hk
    obtain ⟨hl,_⟩ := duo_face g hr ht hc
    have hw₁ : z ∈ Ico r (endTime) := ⟨hu.1,hu.2.trans_lt hy'⟩
    have hu₀ : h.DuoProbe hl.le hz (forward t x.2.1 X) N σ f d₀ := by
      rw [hv]
      exact d.1 n ⟨hn'.1,hc⟩ hl hz hw₁
    exact ⟨he p hi hx h hw hs.le t X hl hz (hr.trans hu.1) hw₁.2 hu₀,
      hf p hi hx h hw hs.le t X hl hz (hr.trans hu.1) hw₁.2 hu₀⟩
  have hp : Cubic.Feed.Each g.grid.logPoint i j r y (fun n z =>
      Cubic.Feed.triplePieces law₀ (V n z) (radiusTime z) N σ) :=
    fun n hₙ z hz hu => (he' n hₙ z hz hu).2.pieces hn₀ hs.le
  have hb₀ : Cubic.Feed.Each g.grid.logPoint i j r y (fun n z =>
      Cubic.Balanced law₀ (V n z)) :=
    fun n hₙ z hz _ => h.records_balanced hm t X (hₙ.2.trans q₀.bound) hz
  have hv₀ := Cubic.Feed.advance_third (a:=Readout.reference h.data) hn₀ hs
    g.grid.logPoint_mono (g.scheduled p hb (Nat.zero_le _)).arc
    (g.grid.first_le (hstart.trans q₀.arc.2)) hstart hp hb₀
    (fun n hₙ z hz _ k l j' => Cubic.Feed.variation_actual
      (h.active (hₙ.2.trans q₀.bound) hz) (h.safe_meas (hₙ.2.trans q₀.bound))
      (h.finite_jet hw (hₙ.2.trans q₀.bound) (forward t x.2.1 X)) k l j') d.2.2
  refine ⟨d.1,?_,d.2.1,?_⟩
  · intro p' q' l
    have hz : r ∈ g.grid.arc i := (g.scheduled p hb (Nat.zero_le _)).arc
    have hu := (he' i ⟨le_rfl,g.grid.first_le (hstart.trans q₀.arc.2)⟩ r hz ⟨le_rfl,hstart⟩).1
    have hsmall := (he₁.small r (hstart.trans hy'.le)).trans
      (one_div_le_one_div_of_le (zero_lt_one.trans p.positive) p.low)
    exact hu.first (hn₀.reach_one (Alarm.Mass.pos r) hsmall).2 hn₀ hs.le
      (TwoLoop.Return.Difference.direction_bound p' q') (Readout.reference h.data) l
  intro n hn' z hz hu i' j' l
  have hh := hn'.2.trans q₀.bound
  obtain ⟨he₀,Y,hY,hv₁,hc,hμ⟩ := he' n hn' z hz hu
  have hsmall := (he₁.small z (hu.2.trans hy'.le)).trans
    (one_div_le_one_div_of_le (zero_lt_one.trans p.positive) p.low)
  have hl : Low (dir i' j') := TwoLoop.Return.Difference.direction_bound _ _
  have hx₀ := he₀.trace (hn₀.reach_one (Alarm.Mass.pos z) hsmall).2 hn₀ hs.le hl
  have hs₀ : Cubic.Feed.Loops law₀ (Readout.reference h.data) z (V n) :=
    Cubic.Feed.loops_of_active (h.active hh hz) (h.safe_meas hh)
      (h.finite_jet hw hh (forward t x.2.1 X)) (hb₀ n hn' z hz hu)
  exact Cubic.Feed.reflected_cubic hs₀ hn₀ hs hsmall hY hv₁ hc hμ
    (fun k l j' => hv₀ k l j' n hn' z hz hu) hl hx₀ l

end Room
end Gauge
end Critical.Shield.Method.Vary
