import Critical.MeterSensorJets
import Critical.TangentSlotSignals
import Critical.TangentThermalSlotEvents

/-! The selected decision is constant on each admitted gauge. Earlier
sites and the heating bounds therefore use exactly the same tape. -/
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Board
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Tangent.Cylindrical.Channel
open scoped FixedMass NNReal
local instance meterSensorSignalsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 350000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B K u : ℝ} {q : Plan β} {m : Method q.setup}

theorem sensor_jets (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) :
    DecisionJets W φ m B := by
  intro A s w h j hj
  exact ⟨fun _ hl => h.stage_eq (hl.le.trans hj), h.frozenSafe_eq hj,
    fun n z => h.frozenNoise_eq (coord n) j z⟩

variable [StandardBorelSpace Ω] [Nonempty Ω]

theorem sensor_signals {A N θ M : ℝ} {w : ℝ × Trajectory.Body × Trajectory.Body}
    {s : Gauge W φ m B A} (d : Board s w N θ M) : d.DecisionSignals := by
  let h := d.room.self_of_nhds
  refine ⟨fun {_} hl => h.frozenSafe_eq hl,fun {_} hl => h.mask_sensor hl,
    fun {_} hl => h.vectorRate_sensor hl,?_⟩
  intro l hl i hi X z
  unfold frozenState state Shot.combined
  rw [h.frozenJet_eq hl, d.frozenMotion_eq]

end Critical.Shield.Method.Vary.Gauge.Board
