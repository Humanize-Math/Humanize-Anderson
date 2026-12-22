import PaperAlignment.ShapeChordFlight
import PaperAlignment.ShapeChordGauge

/-! Scalar combinations of resolved tests on the same good set. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Start
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 600000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
open TwoLoop.Return
open Ward Shield.RollingNoise.Six
open Shield.Alarm Residual.Touch
open Modulation

variable (φ ψ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff)
  {B C γ ℓ t s : ℝ} {E : Set Ω} {δ : ℝ} {y : Contact Ω δ}

theorem Test.shape_scale {T : Ω → Op} (h : Test P E y T C) (r : ℝ) :
    Test P E y (fun z => r • T z) (|r| * C) := by
  intro x x'
  refine ((h x x').scale (abs_nonneg r)).mono le_rfl (.of_forall fun z => ?_)
  change y.S*‖⟪resolved y x z,(r • T z) (resolved y x' z)⟫_ℂ‖ ≤ _
  rw [Shield.Method.Vary.Gauge.Room.scalar_swap,ContinuousLinearMap.smul_apply,inner_smul_right,
    norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact le_of_eq (by ring)

end Critical.Trajectory.FirstContact.Outer.Start
end