import Critical.ModulationRuns
import Critical.PathFrozenMotion

/-! Initial kinetic readings are consequences of the physical path
and the microscopic window. The full clock comes from projections. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance projectedChartResultInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 900000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

  (u : ℝ) {α ρ B : ℝ} (d : LocalPlan (α/2))
  (s : Seed.Plan d.s.β) (m : Method s.setup)

open Method.MeanPath Method.Vary

def ProjectedMotionInputs : Prop :=
  ∃ H ≥ 0, ∃ᶠ B in atTop, ∃ (s : Seed.Plan d.s.β) (m : Method s.setup),
    d.s.β ≤ 10*s.δ ∧ s.δ ≤ d.s.β ∧ Nonempty (Alarm.Family m) ∧ 103 < m.H ∧
    m.ReadyBasis φ (2+1) B ∧ Gauge.crudePrice m + 2 ≤ H ∧
    ∃ᶠ l in atTop, ProjectedRuns φ W u d s m B (rateAt l)

def ProjectedMotionFamily : Prop :=
  ∃ ρ > 0, ∃ᶠ β in 𝓝[>] (0:ℝ),
    ∃ (α : ℝ) (d : LocalPlan (α/2)),
      d.s.β = β ∧ 63 ≤ d.power ∧ ρ ≤ α ∧ 20*α ≤ 1 ∧ ProjectedMotionInputs φ W u d

variable {φ W u d} [StandardBorelSpace Ω] [Nonempty Ω]


theorem ProjectedMotionFamily.frozen (h : ProjectedMotionFamily φ W u) (hT : TalentiSharpSobolev4) :
    FrozenMotionFamily φ W u := by
  obtain ⟨ρ,hρ,hh⟩ := h
  have he : ∀ᶠ β in 𝓝[>] (0:ℝ), β ≤ 1/100000000 :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (ge_mem_nhds (by norm_num : (0:ℝ) < 1/100000000))
  refine ⟨ρ,hρ,(hh.and_eventually he).mono ?_⟩
  rintro β ⟨⟨α,d,rfl,hp,hs,hr,H,hH,h⟩,hu⟩
  have hc : ∀ᶠ B in atTop, Alarm.OffBall.Clipping W φ H (B/2) :=
    ((tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop).atTop_div_const (by norm_num : (0:ℝ) < 2)).eventually
      (Alarm.OffBall.clipping W φ hH)
  refine ⟨α,d,rfl,hp,hs,hr,H,hH,(h.and_eventually (hc.and (eventually_gt_atTop (0:ℝ)))).mono ?_⟩
  rintro B ⟨⟨s,m,hd,hδ,⟨g⟩,hh,ha,hclip,ht⟩,hB,hb⟩
  have hc' : Alarm.OffBall.Clipping W φ (Gauge.crudePrice m+2) (B/2) := by
    obtain ⟨T,hT'⟩ := hB
    exact ⟨T,fun i hi hs => (hT' i hi hs).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by linarith only [hclip]) i.length_pos.le))⟩
  refine ⟨s,m,hd,hδ,⟨g⟩,hh,ha,by linarith only [hclip,Gauge.crudePrice_ge m],
    (ht.and_eventually ((gains W φ m g hh hb hδ hu hT).and
      (uniform_closed W φ m 2 (by norm_num) g hb hT))).mono ?_⟩
  rintro l ⟨hl,hg,hp⟩
  refine hl.frozen hu hb g hc' (fun J => ?_) hg
  obtain ⟨e,he,_⟩ := hp J
  exact ⟨e,he⟩

end Critical.Trajectory.Chart

namespace Critical
open PAM4D FixedMass MeasureTheory Filter Topology Readout
open scoped FixedMass
local instance projectedChartResultTopInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 320000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) (u : ℝ)


variable {φ W u} [StandardBorelSpace Ω] [Nonempty Ω]

theorem theorem_1_1_projected_motion (hT : TalentiSharpSobolev4)
    (h : Trajectory.Chart.ProjectedMotionFamily φ W u) : Theorem11 φ W u :=
  theorem_1_1_frozen_motion hT (h.frozen hT)

theorem critical_window_projected_motion (hT : TalentiSharpSobolev4)
    (h : Trajectory.Chart.ProjectedMotionFamily φ W u) :
    ∃! ν : ℝ → Law, KernelFamily φ W u ν := (theorem_1_1_projected_motion hT h).family

theorem theorem_1_1_from_projected_motion {Y : Type*} [MeasurableSpace Y]
    {Q : ProbabilityMeasure Y} (V : WhiteNoiseLaw (volume : Measure UnitTorus) (Q : Measure Y))
    (hT : TalentiSharpSobolev4) (h : Trajectory.Chart.ProjectedMotionFamily φ W u) :
    Theorem11 φ V u := (theorem_1_1_projected_motion hT h).change_noise V

end Critical
