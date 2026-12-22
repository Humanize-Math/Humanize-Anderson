import Critical.TransitArcScalarRotating
import Critical.TransitArcScalarPathIntegrated
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcScalarPrefixInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local notation "a₀" => Readout.reference h.data
local notation "H₀" => Tangent.Origin.root N
open Cubic.Feed (Wide meanSize tangentSize pairSize)

open Cubic.Warm
open Cubic.Feed (duoScale Low)
open LinearFlow.Meter (metricSymbol)



variable {h} {e : State} {f d₀ : ℝ}
local notation "endTime" => -β*M







def NearAxis (h : g.Room (-M,x,0)) (e : State) (L : Coordinates.Kinetic)
    (s₀ y N σ : ℝ) : Prop :=
  let r := Real.log s₀
  let X := readingVelocity s₀ x.2.1 e
  Cubic.Feed.Each g.grid.logPoint (g.grid.firstFace r) (g.grid.firstFace y) r y
    (fun n z => ‖h.kineticTrace s₀ X n z - σ • L‖ ≤ 106*σ/(Tangent.Origin.root N)^2)

def VariableErrors (h : g.Room (-M,x,0)) (e : State) (L : Coordinates.Kinetic)
    (s₀ y N σ K : ℝ) : Prop :=
  let r := Real.log s₀
  let V := h.records s₀ (readingVelocity s₀ x.2.1 e)
  Cubic.Feed.Each g.grid.logPoint (g.grid.firstFace r) (g.grid.firstFace y) r y
    (fun n z => ∃ Q : Coordinates.Kinetic, ‖Q‖ ≤ 1 ∧ ‖K • Q-L‖ ≤ 106/(Tangent.Origin.root N)^2 ∧
      Cubic.Feed.Scalar.Errors law₀ (Readout.reference h.data) (V n z) (K*σ) N
        (Meter.leading (kinetic x)) (Meter.leadingMark (kinetic x) Q) r z)

def IntegratedPath (h : g.Room (-M,x,0)) (e : State) (s₀ y N σ : ℝ) : Prop :=
  let r := Real.log s₀
  let V := h.records s₀ (readingVelocity s₀ x.2.1 e)
  Cubic.Feed.Scalar.Integrated law₀ V (Readout.reference h.data) g.grid.logPoint
    (g.grid.firstFace r) (g.grid.firstFace y) N σ r y

theorem IntegratedPath.prefix_errors {s₀ z : ℝ} (h₀ : h.IntegratedPath e s₀ y N (K*σ))
    (p : Fit N M θ) (q₀ : g.Shot y) (hn : Wide N) (hs : 0 < σ) (hk : 0 < K)
    (he : Cubic.Feed.Early β M) (hfix : Meter.Trace.FixedWindow N)
    (ha : ‖kinetic x‖ ≤ Meter.radius) (hsmall : ‖kinetic x‖ ≤ H₀/N)
    (hfirst : z ≤ -(2*β)*M) (hz : z ≤ y-Real.log N) (hd : h.NearAxis e L s₀ z N σ) :
    h.VariableErrors e L s₀ z N σ K := by
  have hj := g.grid.first_le ((hz.trans (sub_le_self y (Real.log_nonneg hn.1))).trans q₀.arc.2)
  unfold IntegratedPath at h₀
  refine h₀.rotating hn hs hk hj hz hfix ha hsmall ?_ hd
  intro t ht
  have hh := he.small (t/2) (by linarith only [ht,hfirst])
  rw [radiusTime,Real.sqrt_sq (Real.exp_pos _).le]
  rw [radiusTime,← Real.exp_nat_mul,show ((2:ℕ):ℝ)*(t/2)=t by push_cast; ring] at hh
  exact hh.trans (one_div_le_one_div_of_le (zero_lt_one.trans_le hn.1) p.low)

end Room
end Gauge
end Critical.Shield.Method.Vary
