import Critical.TransitArcLoopCompare
import Critical.TransitArcLoopRun

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcLoopInputsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


def LoopInputs (h : g.Room (-M,x,0)) (e : State) (s₀ y N σ f d₀ : ℝ) :=
  let r := Real.log s₀
  let X := readingVelocity s₀ x.2.1 e
  (∀ n ∈ Icc (g.grid.firstFace r) (g.grid.firstFace (endTime)), ∀ (hn : n < g.grid.k)
    {t : ℝ} (ht : t ∈ g.grid.arc n), t ∈ Ico r (endTime) →
      h.DuoProbe hn.le ht (0,e,0) N σ f d₀) ∧
  Cubic.Feed.LoopControl law₀ (Readout.reference h.data) (h.records s₀ X)
    (h.kineticTrace s₀ X) (h.kineticForce s₀ X) g.grid.logPoint
    (g.grid.firstFace r) (g.grid.firstFace y) r y N σ

variable {h}

include hw in
theorem LoopInputs.tests
    (d : h.LoopInputs e (Tangent.Radii.radius N M θ 0) y N σ f d₀)
    (p : Fit N M θ) (hn : 100 ≤ Real.log N) (hb : β ≤ 1/100000000)
    (hi : MeanPath.Interior (g.sample x) P R u) (hx : Trajectory.Body.Safe β J M x)
    (he : DuoLift W φ m B J R f d₀ N) (hs : 0 < σ)
    (hm : MovingProbes m) (hf : ReflectedLaw W φ m B N) (hy : y ≤ -(2*β)*M) (q₀ : g.Shot y) :
    let t := Tangent.Radii.radius N M θ 0
    h.LoopTests t (readingVelocity t x.2.1 e) (Real.log t) y N σ := by
  intro t
  let X := readingVelocity t x.2.1 e
  have hr : -M ≤ Real.log t := duo_start p hn
  have ht : Real.log t < endTime := (first_early p).trans_lt
    (by linarith only [mul_le_mul_of_nonneg_right hb g.pos.le,g.pos])
  have hg : 0 < x.2.1 := h.data.g_positive.trans_eq (values h.pos x h.inside).2.1
  have hv : forward t x.2.1 X = (0,e,0) := reading_forward (p.pos (Nat.zero_le _)) hg e
  constructor
  · intro n hn' z hz hu
    obtain ⟨hk,_⟩ := duo_face g hr ht hn'.2
    refine h.zero_on_closed hw t X hr ht hn'.2 ?_ hz hu
    intro w hw' hw₀
    exact he p hi hx h hw hs.le t X hk hw' (hr.trans hw₀.1) hw₀.2
      (by rw [hv]; exact d.1 n hn' hk hw' hw₀)
  refine d.2.integrated (zero_lt_one.trans p.positive) hs g.grid.logPoint_mono
    (g.scheduled p hb (Nat.zero_le _)).arc ?_ ?_
  · intro n h₁ z hz hu
    have hk := h₁.2.trans q₀.bound
    refine ⟨?_,h.kineticTrace_deriv hw hm t X hk hz,rfl,h.records_real hw hk t X z,
      h.reflected t X hk hz hi hx p hf (hu.2.trans hy)⟩
    exact Cubic.Feed.loops_of_active (h.active hk hz) (h.safe_meas hk)
      (h.finite_jet hw hk (forward t x.2.1 X)) (h.records_balanced hm t X hk hz)
  intro z k
  have hω : (Readout.reference h.data).ω (-k) = (Readout.reference h.data).ω k :=
    TwoLoop.Physical.symbol_even (G:=h.data.G) k
  rw [Cubic.coeff,Cubic.coeff,multiplier,multiplier,hω]

end Room
end Gauge
end Critical.Shield.Method.Vary
