import Critical.TangentDuoMove
import Critical.TangentDuoContract
import Critical.TransitFlatSignal

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoTableFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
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





open Trajectory (direction)
namespace FlatBoard
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (b : FlatBoard h θ D₀)
local notation "r₀" => Tangent.Radii.radius A A θ 0

/-- All uncorrected rows come from the physical operator. Only the point
norm uses the compensated Gaussian direction. -/
def terminalRows : Tangent.Match.Readings MatrixData where
  m i := (s.flat_shot b.grid i).massRow h b.room (r₀)
  b i := (s.flat_shot b.grid i).varianceRow h b.room (r₀)
  z i := (s.flat_shot b.grid i).kineticRow h b.room (r₀)
  D i X := b.observedDepth i X (s.flat_shot b.grid i)
  U i := ((s.flat_shot b.grid i).channels h (r₀)).cost ν₀ ((Real.exp (b.grid.atTime i))^2)
  F i := Shot.firstFourth ((s.flat_shot b.grid i).pairedSymbol h b.room (r₀))
    (Real.exp (b.grid.atTime i))

theorem terminal_F_nonneg (i : ℕ) (X : Tangent.Match.Velocity MatrixData) :
    0 ≤ b.terminalRows.F i X :=
  TwoLoop.Return.Difference.Fourth.limit_nonnegative (sq_nonneg _) _

theorem terminal_D_eq (i : ℕ) (X : Tangent.Match.Velocity MatrixData) :
    b.terminalRows.D i X = b.observedDepth i X (s.flat_shot b.grid i) := rfl

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
