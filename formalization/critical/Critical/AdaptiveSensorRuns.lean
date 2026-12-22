import Critical.AdaptiveColumnRuns
import Critical.SensorRuns

noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance adaptiveSensorRunsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1550000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

  (u : ℝ) {α ρ B : ℝ} (d : LocalPlan (α/2))
  (s : Seed.Plan d.s.β) (m : Method s.setup)

open Method.MeanPath Method.Vary

open Alarm.Selection

variable [StandardBorelSpace Ω] [Nonempty Ω]

/-- The same measuring rule supplies both the varying-grid estimates
and the visit bounds required for its selected directions. -/
def RatedSensors (B γ κ : ℝ) (hu : d.s.β ≤ 1/100000000) : Prop :=
  RowSensorRunsWith φ W d s m B κ hu
    (fun J V r => ∀ᶠ N in atTop, Batch.VisitRates W φ m B J V γ N r κ)

variable {φ W d s m}

theorem RatedSensors.directions {γ κ K u H : ℝ} {hu : d.s.β ≤ 1/100000000}
    (h : RatedSensors φ W d s m B γ κ hu)
    (hc : Calibrated φ W d s m B H) (hB : 0 < B) (hT : TalentiSharpSobolev4)
    (hg : ∀ᶠ N in atTop, Nonempty (Gauge W φ m B N))
    (hw : Gauge.Board.SensorSetup W φ m B K u) (hs : Gauge.Board.RestartCover W φ m B K)
    (hclip : Alarm.OffBall.Clipping W φ (2*H) B)
    (h₁ : Alarm.OffBall.Clipping W φ 64 B) (hhalf : Alarm.OffBall.Clipping W φ H (B/2))
    (hdeep : Alarm.OffBall.Clipping W φ (128*H) B) :
    RatedDirections φ W d s m B γ κ hu := by
  have hjets : Gauge.Board.DecisionJets W φ m B := Gauge.Board.sensor_jets W φ m B
  have hwidth : Gauge.Board.SensorLayout W φ m B :=
    ⟨K,(le_max_right _ _).trans hw.width,hw.localized⟩
  exact (RowSensorRunsWith.slot h hc hB hT hg hw hs).direction
    hc hclip h₁ hhalf hdeep hjets hwidth hB hT hg

end Critical.Trajectory.Chart
