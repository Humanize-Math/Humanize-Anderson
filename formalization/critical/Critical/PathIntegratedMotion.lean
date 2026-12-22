import Critical.PathCostMotion
import Critical.ResidualRuns

/-! The first reading and its backward mass estimate are internal
to the proof from the integrated profiles. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance rsIntegratedChartResultInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 900000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

  (u : ℝ) {α ρ B : ℝ} (d : LocalPlan (α/2))
  (s : Seed.Plan d.s.β) (m : Method s.setup)

open Method.MeanPath Method.Vary

def IntegratedMotionInputs : Prop :=
  ∃ H ≥ 0, ∃ᶠ B in atTop, ∃ (s : Seed.Plan d.s.β) (m : Method s.setup),
    d.s.β ≤ 10*s.δ ∧ s.δ ≤ d.s.β ∧ Nonempty (Alarm.Family m) ∧ 103 < m.H ∧
    m.ReadyBasis φ (2+1) B ∧ Gauge.crudePrice m + 2 ≤ H ∧
    ∃ᶠ l in atTop, IntegratedRuns φ W u d s m B (rateAt l)

def IntegratedMotionFamily : Prop :=
  ∃ ρ > 0, ∃ᶠ β in 𝓝[>] (0:ℝ),
    ∃ (α : ℝ) (d : LocalPlan (α/2)),
      d.s.β = β ∧ 63 ≤ d.power ∧ ρ ≤ α ∧ 20*α ≤ 1 ∧ IntegratedMotionInputs φ W u d


variable {φ W u d} [StandardBorelSpace Ω] [Nonempty Ω]

theorem IntegratedMotionInputs.cost (h : IntegratedMotionInputs φ W u d)
    (hu : d.s.β ≤ 1/100000000) (hT : TalentiSharpSobolev4) :
    CostMotionInputs φ W u d := by
  obtain ⟨H,hH,h⟩ := h
  refine ⟨H,hH,(h.and_eventually (eventually_gt_atTop (0:ℝ))).mono ?_⟩
  rintro B ⟨⟨s,m,hd,hδ,⟨g⟩,hh,ha,hclip,ht⟩,hb⟩
  refine ⟨s,m,hd,hδ,⟨g⟩,hh,ha,hclip,(ht.and_eventually
    ((uniform_closed W φ m 2 (by norm_num) g hb hT).and
      (gains W φ m g hh hb hδ hu hT))).mono ?_⟩
  rintro l ⟨hr,hp,hg⟩
  exact hr.cost hb g (fun J => by obtain ⟨e,he,_⟩ := hp J; exact ⟨e,he⟩) hg

theorem IntegratedMotionFamily.cost (h : IntegratedMotionFamily φ W u)
    (hT : TalentiSharpSobolev4) : CostMotionFamily φ W u := by
  obtain ⟨ρ,hρ,hh⟩ := h
  have he : ∀ᶠ β in 𝓝[>] (0:ℝ), β ≤ 1/100000000 :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (ge_mem_nhds (by norm_num : (0:ℝ) < 1/100000000))
  refine ⟨ρ,hρ,(hh.and_eventually he).mono ?_⟩
  rintro β ⟨⟨α,d,rfl,hp,hs,hr,h⟩,hu⟩
  exact ⟨α,d,rfl,hp,hs,hr,h.cost hu hT⟩

end Critical.Trajectory.Chart

namespace Critical
open PAM4D FixedMass MeasureTheory Filter Topology Readout
open scoped FixedMass
local instance rsIntegratedChartResultTopInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 320000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) (u : ℝ)


variable {φ W u} [StandardBorelSpace Ω] [Nonempty Ω]

theorem theorem_1_1_integrated_motion (hT : TalentiSharpSobolev4)
    (h : Trajectory.Chart.IntegratedMotionFamily φ W u) : Theorem11 φ W u :=
  theorem_1_1_cost_motion hT (h.cost hT)

theorem critical_window_integrated_motion (hT : TalentiSharpSobolev4)
    (h : Trajectory.Chart.IntegratedMotionFamily φ W u) :
    ∃! ν : ℝ → Law, KernelFamily φ W u ν := (theorem_1_1_integrated_motion hT h).family

theorem theorem_1_1_from_integrated_motion {Y : Type*} [MeasurableSpace Y]
    {Q : ProbabilityMeasure Y} (V : WhiteNoiseLaw (volume : Measure UnitTorus) (Q : Measure Y))
    (hT : TalentiSharpSobolev4) (h : Trajectory.Chart.IntegratedMotionFamily φ W u) :
    Theorem11 φ V u := (theorem_1_1_integrated_motion hT h).change_noise V

end Critical
