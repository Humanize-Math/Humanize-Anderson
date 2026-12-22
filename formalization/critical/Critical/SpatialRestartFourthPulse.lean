import Critical.SpatialTotalPhysical
import Critical.SpatialTotalPanels
import Critical.SpatialRestartFourthJoint

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance quarticJointPulseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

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

namespace Room


variable (h : s.Room w)
set_option Elab.async false
open Shot Alarm.OffBall
variable {η C T t : ℝ} {ζ₀ : Spatial.Deep.Depth}




/-- Fourth moment estimate on the family of rate thresholds used in inward continuation. -/
def JointChain (ζ₀ : Spatial.Deep.Depth)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) : Prop :=
  ∀ᶠ l in atTop, ∀ J : ℝ, Spatial.Deep.SoftJoint ζ₀ W φ m 2 B J ((rateAt l).height φ β J)

/-- Fourth-power budget for a thermal forcing, including spatial integrability. -/
def HeatPower (a : Contact (ℕ → Ω) β) (z : ℕ → Ω) (D C : ℝ) :=
  ∀ f : UnitTorusL2, ‖f‖ ≤ C →
    (∀ᵐ x ∂(volume : Measure UnitTorus), ‖f x‖ ≤ C/a.S) →
    Spatial.Fourth.Cost (a.G z f) (D*a.S^2)

theorem HeatPower.mono {a : Contact (ℕ → Ω) β} {z : ℕ → Ω} {U V : ℝ}
    (h : HeatPower a z U C) (hd : U ≤ V) : HeatPower a z V C :=
  fun f hf hp => (h f hf hp).mono (mul_le_mul_of_nonneg_right hd (sq_nonneg _))

end Room
end Gauge
end Critical.Shield.Method.Vary
