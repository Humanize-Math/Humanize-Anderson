import PaperAlignment.PowerSigmaNoise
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
local instance sigmaReadNoisePointFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 350000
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

theorem noiseReads_iff {z z' : ℕ → Ω} {x : UnitTorus} {R : ℝ} :
    NoiseReads W z z' x R ↔
      ∀ (k : ℕ) (f : RealTorusL2),
      (∀ᵐ a ∂(volume : Measure UnitTorus), a ∉ testing R x → f a = 0) →
      W.evaluate f (z k) = W.evaluate f (z' k) := by
  constructor
  · intro hm k f hf
    have hu := congrFun hm.eq (k,⟨f,hf⟩)
    unfold rawRead at hu
    exact hu
  intro hm U hs
  unfold rawRead
  funext i
  exact hm i.1 i.2.val (i.2.property.mono fun a ha hn => ha (fun h => hn (hs h)))

end Room
end Gauge
end Critical.Shield.Method.Vary
end

