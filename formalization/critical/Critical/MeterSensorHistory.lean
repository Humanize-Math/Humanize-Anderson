import Critical.MeterSensorJets
import Critical.MeterSensorCandidate
import Critical.TangentThermalEnergyDense
import Critical.SpatialRestartCandidate

/-! The selected decision is constant on each admitted gauge. Earlier
sites and the heating bounds therefore use exactly the same tape. -/
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Board
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Tangent.Cylindrical.Channel
open scoped FixedMass NNReal
local instance commonHistoryDecisionInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 350000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B K u : ℝ} {q : Plan β} {m : Method q.setup}

theorem sensor_identity (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) :
    SensorIdentity W φ m B := by
  intro A s w h j hj
  exact ⟨fun _ hl => h.stage_eq (hl.le.trans hj), h.frozenSafe_eq hj,
    fun z => h.frozenNoise_eq (coord _) j z⟩

variable [StandardBorelSpace Ω] [Nonempty Ω]

theorem SensorSetup.heated (h : SensorSetup W φ m B K u)
    (hB : 0 < B) (hf : Alarm.Family m)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hu : β ≤ 1/100000000) (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) :
    HeatedPlates W φ m B (plateDepth (frozenExponent q m.H K)) :=
  Room.heat_on_plate W φ m hB hf (ζ₀:=plateDepth (frozenExponent q m.H K)) h.spatial
    hT hh hδ hu hg

end Critical.Shield.Method.Vary.Gauge.Board
