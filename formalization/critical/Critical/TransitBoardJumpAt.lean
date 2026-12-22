import Critical.TangentDuoGridTest
import Critical.TransitFlatLast

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance boardJumpAtFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
 
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical


open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}



variable {h : s.Room w} {D₀ : ℝ}


open Tangent.Match
variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "Column" => Tangent.Match.Velocity MatrixData

def SwitchAt (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R θ S A : ℝ) : Prop :=
  ∀ {s : Gauge W φ m B A} {x : State} {h : s.Room (-A,x,0)} (b : FlatBoard h θ S),
    Trajectory.Body.Safe β J A x → Through (s.sample x) P (-β*A) R →
    FlatBoard.CommonDecision h → x.2.1^2 * A ≤ 128 → ‖x.2.1‖ ≤ 1 →
    ∀ {X : Column} {H : ℝ}, 0 < H →
    ‖forward (Tangent.Radii.radius A A θ 0) x.2.1 X‖ ≤ Real.exp (4*A)*H →
    |Shot.factor A (Tangent.Radii.radius A A θ 0) x.2.1 X| ≤ H →
    (∀ i ≤ b.grid.part.count, b.terminalRows.D i X ≤ H) →
    ∀ {j : ℕ}, s.terminalCut ≤ j → ∀ (hj : j < s.grid.k), s.grid.logPoint (j+1) = -β*A →
    h.RawSwitch hj (forward (Tangent.Radii.radius A A θ 0) x.2.1 X) H (β/100) 0

end Gauge
end Critical.Shield.Method.Vary
