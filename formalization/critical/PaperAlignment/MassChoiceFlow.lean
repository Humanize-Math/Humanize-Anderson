import PaperAlignment.JointMassFlow
import PaperAlignment.TargetChoice

noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance massChoiceFlowFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1150000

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


theorem paper_mass_choice {ε : ℝ} (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) (he : 0 < ε) :
    ∃ δ > 0, ∀ᶠ β in 𝓝[>] (0:ℝ), 0 < β ∧ β ≤ 1/100000000 ∧
      ∀ᶠ B in atTop, 0 < B ∧ InputMethods W φ β B δ ε ∧
        ∃ (s : Seed.Plan β) (m : Method s.setup),
          β ≤ 10*s.δ ∧ s.δ ≤ β ∧ Nonempty (Alarm.Family m) ∧ 103 < m.H ∧
          (∀ᶠ L in atTop, Nonempty (Method.Vary.Gauge W φ m B L)) ∧
          ClockFamily W φ m B ∧ Gauge.PrescribeMass W φ m B ∧
          Gauge.NaturalFlows W φ m B ∧ Gauge.OpenFlows W φ m B δ ε := by
  obtain ⟨δ,hδ,ht⟩ := paper_mass_flow φ W he
  refine ⟨δ,hδ,?_⟩
  filter_upwards [ht] with β ⟨hp,hu,h⟩
  refine ⟨hp,hu,?_⟩
  filter_upwards [h] with B ⟨hb,h₀,s,m,h₁,h₂,hd,h₃,hg,hc,hm,hn,ho⟩
  exact ⟨hb,h₀,s,m,h₁,h₂,hd,h₃,hg,hc,hm.prescribe hd.some h₃ hb h₂ hu,hn,ho⟩

#print axioms paper_mass_choice
end Critical.Trajectory.Chart
