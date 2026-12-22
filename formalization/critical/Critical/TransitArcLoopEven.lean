import Critical.TransitArcLoopReality
import Critical.TransitArcLoopCancel
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace ComplexConjugate
local instance loopEvenBaseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 640000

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




namespace Room.LoopReflection


local notation "I" => Grid 4
local notation "Op" => UnitTorusOperator
local notation "e" => torusOperatorMode 1
local notation "Bloc" => Tangent.Match.Velocity Lifts.MatrixData
open Cubic (liftWave gradient drive)
open Outer.Residual

theorem real_lift {a : RealAxis.HeatSymbol} (ha : ∀ k, a.ω (-k) = a.ω k)
    (t : ℝ) {V : Op} (hv : PreservesReal V) : PreservesReal (liftWave a t V) := by
  have hg : PreservesReal (green a (radiusTime t)) := by
    intro f
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    rw [conjugate_mode,green_repr a (Alarm.Mass.pos t),green_repr a (Alarm.Mass.pos t),
      conjugate_mode,map_mul,Complex.conj_ofReal,ha]
  intro f
  simp only [liftWave,ContinuousLinearMap.add_apply,ContinuousLinearMap.one_apply,
    ContinuousLinearMap.mul_apply,map_add,hg _,hv _]

theorem real_gradient {a : RealAxis.HeatSymbol} (ha : ∀ k, a.ω (-k) = a.ω k) (v : State)
    (t : ℝ) {V : Op} (hv : PreservesReal V) (i : I) :
    unitTorusL2Conjugation (gradient a v t V i) = gradient a v t V (-i) := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [conjugate_mode,Cubic.gradient_repr,Cubic.gradient_repr,map_mul,Complex.conj_ofReal,
    ← conjugate_mode,real_lift ha t hv,unitTorusL2Conjugation_mode,Cubic.kineticRate,
    Cubic.kineticRate,even_matrix,even_matrix]

theorem real_drive {a : RealAxis.HeatSymbol} (ha : ∀ k, a.ω (-k) = a.ω k) (v : State)
    (t : ℝ) {V D : Op} (hv : PreservesReal V) (hd : PreservesReal D) (i : I) :
    unitTorusL2Conjugation (drive a v D t V i) = drive a v D t V (-i) := by
  rw [drive,drive,map_neg,map_add,real_gradient ha v t hv,hd,real_lift ha t hv,
    unitTorusL2Conjugation_mode]

end Room.LoopReflection
end Gauge
end Critical.Shield.Method.Vary
