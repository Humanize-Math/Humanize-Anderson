import Critical.TransitArcScalarAlong
import Critical.SpatialRestartSwitchSpec

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcOrderedJumpInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


theorem PathProbes.ordered_jumps
    (d : h.PathProbes e (Tangent.Radii.radius N M θ 0) N σ f d₀)
    (p : Fit N M θ) (hn : 100 ≤ Real.log N) (hb : β ≤ 1/100000000)
    (hi : MeanPath.Interior (g.sample x) P R u) (hx : Trajectory.Body.Safe β J M x)
    (hj : RawTurns W φ m B J R f d₀ d₀ N)
    (fr : g.FreeLevel x) (hg' : ‖x.2.1‖ ≤ 1) (hs : 0 ≤ σ)
    (hsp : ‖((0:ℝ),e,(0:State))‖ ≤ Real.exp (7*M)*σ)
    (q₀ : g.Shot y) (q₁ : g.Shot (endTime))
    (hstart : Real.log (Tangent.Radii.radius N M θ 0) ≤ y) (hy' : y < endTime)
    (hc₁ : 1 ≤ Fintype.card ι) (hc : Fintype.card ι ≤ 5) (k l : ι → Grid 4) :
    let t := Tangent.Radii.radius N M θ 0
    let r := Real.log t
    let i := g.grid.firstFace r
    let j := g.grid.firstFace y
    let V := h.records t (readingVelocity t x.2.1 e)
    Jumps k l g.grid.logPoint (Cubic.Ordered.basic law₀ V k l) i j (fun _ => Real.exp (-f*N/64)) ∧
    Jumps k l g.grid.logPoint (Cubic.Ordered.marked law₀ V k l) i j (fun _ => Real.exp (-f*N/64)*σ) := by
  intro t r i j V
  let X := readingVelocity t x.2.1 e
  have hr : -M ≤ r := duo_start p hn
  have ht : r < endTime := hstart.trans_lt hy'
  have hg : 0 < x.2.1 := h.data.g_positive.trans_eq (values h.pos x h.inside).2.1
  have hv : forward t x.2.1 X = (0,e,0) := reading_forward (p.pos (Nat.zero_le _)) hg e
  have hk : j ≤ g.grid.firstFace (endTime) := g.grid.first_le (hy'.le.trans q₁.arc.2)
  have hl := (duo_face g hr ht hk).1
  refine hj (t:=t) (i:=i) p hi hx h X fr q₀ hy' hl hg' hs (by rw [hv];exact hsp) ?_ hc₁ hc k l
  intro n hn' hk₀
  obtain ⟨hl₀,hr₀⟩ := Finset.mem_Ico.mp hn'
  have hu : n+1 ≤ g.grid.firstFace (endTime) := (show n+1 ≤ j from hr₀).trans hk
  have he₀ := (duo_face g hr ht hu).2
  have hz : r ≤ g.grid.logPoint (n+1) := (g.scheduled p hb (Nat.zero_le _)).arc.2.trans
    (g.grid.logPoint_mono (Nat.succ_le_succ hl₀))
  have hright : n < g.grid.k := hk₀.le
  rw [hv]
  exact ⟨hr.trans hz,
    d.1 n ⟨hl₀,(Nat.le_succ n).trans hu⟩ hright (g.grid.arc_right n) ⟨hz,he₀⟩,
    d.1 (n+1) ⟨hl₀.trans (Nat.le_succ n),hu⟩ hk₀ (g.grid.arc_left (n+1)) ⟨hz,he₀⟩,
    d.2 n ⟨hl₀,hu⟩ hright⟩

end Room
end Gauge
end Critical.Shield.Method.Vary
