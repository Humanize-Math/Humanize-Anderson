import PaperAlignment.CommonEndpointComplete
import PaperAlignment.CommonEndpointInteger

/-! The n⁻⁷⁰ test and finite families on the same physical method. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance endpointSingleFinalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 900000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

  (u : ℝ) {α ρ B : ℝ} (d : LocalPlan (α/2))
  (s : Seed.Plan d.s.β) (m : Method s.setup)

open Method.MeanPath Method.Vary

open Alarm.Selection

variable [StandardBorelSpace Ω] [Nonempty Ω]

variable {φ W u d s}


variable {β : ℝ} {a : Seed.Plan β} {m : Method a.setup}

theorem paper_single_detector_fields (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) :
    ∃ α > 0, ∃ᶠ β in 𝓝[>] (0:ℝ),
      ∃ᶠ B in atTop, ∃ (s : Seed.Plan β) (m : Method s.setup),
        β ≤ 10*s.δ ∧ s.δ ≤ β ∧ Nonempty (Alarm.Family m) ∧ 103 < m.H ∧
        m.ReadyBasis φ (2+1) B ∧ Gauge.InitialOnStrips W φ m B ∧ DetectorFields W φ m B α ∧
        SingleDetectorFields W φ m B α ∧ IntegerDetectorFields W φ m B α ∧
        ClosedPowerFields W φ m B α ∧
      β ≤ 1/100000000 ∧ 0 < B ∧ ClockFamily W φ m B := by
  obtain ⟨α,ha,hh⟩ := paper_detector_fields φ W
  refine ⟨α,ha,hh.mono fun β hβ => hβ.mono ?_⟩
  rintro B ⟨s,m,h₁,h₂,hd,h₃,h₄,h₅,hf,hp,hu,hb,hc⟩
  exact ⟨s,m,h₁,h₂,hd,h₃,h₄,h₅,hf,hf.single,hf.single.integers,hp,hu,hb,hc⟩

#print axioms paper_single_detector_fields

end Critical.Trajectory.Chart
