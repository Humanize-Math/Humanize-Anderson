import PaperAlignment.ReferenceFields

/-! A common concrete screening method with the finite-part and direction estimates. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance referenceCompleteFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem paper_power_fields (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) :
    ∃ α > 0, ∃ᶠ β in 𝓝[>] (0:ℝ),
      ∃ᶠ B in atTop, ∃ (s : Seed.Plan β) (m : Method s.setup),
        β ≤ 10*s.δ ∧ s.δ ≤ β ∧ Nonempty (Alarm.Family m) ∧ 103 < m.H ∧
        m.ReadyBasis φ (2+1) B ∧ Gauge.InitialOnStrips W φ m B ∧ PowerFields W φ m B α ∧
      β ≤ 1/100000000 ∧ 0 < B ∧ ClockFamily W φ m B := by
  obtain ⟨a,ha,hh⟩ := paper_clock_fields φ W
  refine ⟨a,ha,hh.mono fun β hβ => hβ.mono ?_⟩
  rintro B ⟨s,m,h₁,h₂,hd,h₃,h₄,h₅,hf,hu,hb,hc⟩
  exact ⟨s,m,h₁,h₂,hd,h₃,h₄,h₅,hf.power hu hb hd.some hc,hu,hb,hc⟩

end Critical.Trajectory.Chart
