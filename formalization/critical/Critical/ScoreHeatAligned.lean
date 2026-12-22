import Critical.ScoreHeatScreens
import Critical.ScoreAligned

noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance heatAlignedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 900000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

  (u : ℝ) {α ρ B β b H : ℝ} (d : LocalPlan (α/2))
  (s : Seed.Plan d.s.β) (m : Method s.setup)

open Method.MeanPath Method.Vary



open Alarm.Selection


theorem calibrated_heat (p : Alarm.Selection.Parameters α b β) (hT : TalentiSharpSobolev4)
    (hH : p.completeCost φ ≤ H) (hB : 0 < B) (l : Shield.Alarm.Direct.List) :
    ∀ᶠ n in atTop,
      let m := p.heatCandidate φ W B l n
      Calibrated φ W p.readout (p.heatSeed φ W B) m B H ∧
        Gauge.HeatSource W φ m B H ∧ Gauge.HeatSource W φ m.half B H ∧
        Gauge.HeatSource W φ m.half.half B H ∧
        Screens W φ m.half 2 B (Gauge.crudePrice m.half + 13) ∧
        Screens W φ m.half.half 2 B (Gauge.crudePrice m.half.half + 13) := by
  filter_upwards [p.heatScreens φ W B l hB hT] with n hn
  obtain ⟨h₀,h₁,h₂⟩ := p.heatSources φ W B l n hH
  refine ⟨⟨?_,rfl,rfl,rfl,rfl,rfl,(p.heatLoss φ W B).symm,rfl,rfl,
    ⟨Alarm.Selection.family (p.heatWidth_nonneg φ W B) l n (p.heatScheme φ W B)⟩,
    p.heatCandidate_ready φ W B l n,h₀.clip,hn.1⟩,h₀,h₁,h₂,hn.2⟩
  change β ≤ 10*(β/2)
  linarith only [p.positive]

end Critical.Trajectory.Chart
