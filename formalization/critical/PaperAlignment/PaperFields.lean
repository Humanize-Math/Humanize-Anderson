import PaperAlignment.FieldActual
import PaperAlignment.FieldStrips

/-! Common fields on strips in the original L, c, q, G coordinates. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance commonStripsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable {φ W u d s m}

theorem paper_fields (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) :
    ∃ α > 0, ∃ᶠ β in 𝓝[>] (0:ℝ),
      ∃ᶠ B in atTop, ∃ (s : Seed.Plan β) (m : Method s.setup),
        β ≤ 10*s.δ ∧ s.δ ≤ β ∧ Nonempty (Alarm.Family m) ∧ 103 < m.H ∧
        m.ReadyBasis φ (2+1) B ∧ FieldsOnStrips W φ m B α := by
  obtain ⟨α,ha,h⟩ := actual_fields φ W
  have hb : ∀ᶠ β in 𝓝[>] (0:ℝ), β ≤ 1 :=
    (ge_mem_nhds zero_lt_one : ∀ᶠ β in 𝓝 (0:ℝ), β ≤ 1).filter_mono nhdsWithin_le_nhds
  refine ⟨α,ha,(h.and_eventually hb).mono ?_⟩
  rintro β ⟨hβ,hu⟩
  refine hβ.mono ?_
  rintro B ⟨s,m,h₁,h₂,h₃,h₄,h₅,hf⟩
  exact ⟨s,m,h₁,h₂,h₃,h₄,h₅,fieldsOnStrips hf hu⟩

end Critical.Trajectory.Chart
