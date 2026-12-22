import Critical.SpatialRestartGreenRare
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Board.Green
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap
local instance scalarGreenBridgeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 300000
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
open Shot.Thermal Tangent Decay
variable {Y : Type} [MeasurableSpace Y] {β τ r κ C D L : ℝ} {a b : Contact Y β}

theorem image_restart (ha : a.a = b.a) (z : Y) (v : Trajectory.Body)
    (V U : Op) (x : PT) :
    image a b z (Shot.sandwich b z v U) x =
      Reading.report a.positive (Shot.sandwich a z v V) x + Reading.jump a z (V-U) x := by
  have he : a.b.ref.D = b.b.ref.D :=
    a.principal.trans ((congrArg RealAxis.HeatSymbol.D ha).trans b.principal.symm)
  rw [Reading.entry_restart a b z he ha v V U x,sub_add_cancel,Reading.slip_entry,
    Reading.report_pulse,Reading.carry_entry a b ha,image,mul_sub,mul_sub]
  abel

end Critical.Shield.Method.Vary.Gauge.Board.Green
