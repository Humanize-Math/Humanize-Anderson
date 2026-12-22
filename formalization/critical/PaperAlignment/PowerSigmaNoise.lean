import PaperAlignment.PowerSigmaFace
import Critical.TangentFlowPulseTape
import Critical.SpatialRestartMacroCore
import Critical.BornHistory

/-! A single exceptional set for all balls. On its complement, agreement
of the unsmoothed noise on a ball implies agreement of the regularized
tape on a smaller ball whenever the ball contains the probes' supports. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance sigmaRawFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 65000
set_option pp.deepTerms false
set_option Elab.async false

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Tangent.Origin TwoLoop.Physical

namespace Gauge


namespace Room
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "I" => Grid 4
variable (h : s.Room w)
open Outer.Modulation
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
local notation "e" => torusOperatorMode 1
local notation "ν₁" => Seed.product P

open RealAxis.HeatSymbol Outer Outer.Residual
open Alarm.OffBall.Collar

open Alarm.OffBall
open Metric TopologicalSpace

def NoiseReads (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (z z' : ℕ → Ω) (x : UnitTorus) (R : ℝ) : Prop :=
  ∀ U : Set UnitTorus, U ⊆ testing R x → rawRead W U z = rawRead W U z'

theorem NoiseReads.mono {z z' : ℕ → Ω} {x y : UnitTorus} {R r : ℝ}
    (h : NoiseReads W z z' x R) (hsub : testing r y ⊆ testing R x) :
    NoiseReads W z z' y r := by
  exact fun U hU => h U (hU.trans hsub)

theorem NoiseReads.eq {z z' : ℕ → Ω} {x : UnitTorus} {R : ℝ}
    (h : NoiseReads W z z' x R) :
    rawRead W (testing R x) z = rawRead W (testing R x) z' :=
  h _ Set.Subset.rfl

end Room
end Gauge
end Critical.Shield.Method.Vary
end

