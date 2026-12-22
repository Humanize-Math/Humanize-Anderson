import Critical.FastRuns
import Critical.PathFocusedMotion

/-! Physical motion using the concrete terminal measurements at the
two cutoff scales and their anchored response estimates. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance costChartResultInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 900000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

  (u : ℝ) {α ρ B : ℝ} (d : LocalPlan (α/2))
  (s : Seed.Plan d.s.β) (m : Method s.setup)

open Method.MeanPath Method.Vary

def CostMotionInputs : Prop :=
  ∃ H ≥ 0, ∃ᶠ B in atTop, ∃ (s : Seed.Plan d.s.β) (m : Method s.setup),
    d.s.β ≤ 10*s.δ ∧ s.δ ≤ d.s.β ∧ Nonempty (Alarm.Family m) ∧ 103 < m.H ∧
    m.ReadyBasis φ (2+1) B ∧ Gauge.crudePrice m + 2 ≤ H ∧
    ∃ᶠ l in atTop, CostRuns φ W u d s m B (rateAt l)

def CostMotionFamily : Prop :=
  ∃ ρ > 0, ∃ᶠ β in 𝓝[>] (0:ℝ),
    ∃ (α : ℝ) (d : LocalPlan (α/2)),
      d.s.β = β ∧ 63 ≤ d.power ∧ ρ ≤ α ∧ 20*α ≤ 1 ∧ CostMotionInputs φ W u d

variable {φ W u d}

theorem CostMotionInputs.focused (h : CostMotionInputs φ W u d) :
    FocusedMotionInputs φ W u d := by
  obtain ⟨H,hH,h⟩ := h
  refine ⟨H,hH,h.mono ?_⟩
  rintro B ⟨s,m,hd,hδ,g,hh,ha,hclip,ht⟩
  exact ⟨s,m,hd,hδ,g,hh,ha,hclip,ht.mono fun _ hr => hr.focused⟩

theorem CostMotionFamily.focused (h : CostMotionFamily φ W u) :
    FocusedMotionFamily φ W u := by
  obtain ⟨ρ,hρ,hh⟩ := h
  refine ⟨ρ,hρ,hh.mono ?_⟩
  rintro β ⟨α,d,hβ,hp,hs,hr,h⟩
  exact ⟨α,d,hβ,hp,hs,hr,h.focused⟩

end Critical.Trajectory.Chart

namespace Critical
open PAM4D FixedMass MeasureTheory Filter Topology Readout
open scoped FixedMass
local instance costChartResultTopInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 320000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) (u : ℝ)


variable {φ W u} [StandardBorelSpace Ω] [Nonempty Ω]

theorem theorem_1_1_cost_motion (hT : TalentiSharpSobolev4)
    (h : Trajectory.Chart.CostMotionFamily φ W u) : Theorem11 φ W u :=
  (h.focused.observations hT).result

theorem critical_window_cost_motion (hT : TalentiSharpSobolev4)
    (h : Trajectory.Chart.CostMotionFamily φ W u) :
    ∃! ν : ℝ → Law, KernelFamily φ W u ν := (theorem_1_1_cost_motion hT h).family

theorem theorem_1_1_from_cost_motion {Y : Type*} [MeasurableSpace Y]
    {Q : ProbabilityMeasure Y} (V : WhiteNoiseLaw (volume : Measure UnitTorus) (Q : Measure Y))
    (hT : TalentiSharpSobolev4) (h : Trajectory.Chart.CostMotionFamily φ W u) :
    Theorem11 φ V u := (theorem_1_1_cost_motion hT h).change_noise V

end Critical


