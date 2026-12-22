import Critical.RingsRuns
import Critical.PathOperatorMotion

/-! Path result with direction estimates only on the physical
mass-zero sections. Terminal control of both strips is derived. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance facetChartResultInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 900000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

  (u : ℝ) {α ρ B : ℝ} (d : LocalPlan (α/2))
  (s : Seed.Plan d.s.β) (m : Method s.setup)

open Method.MeanPath Method.Vary

def FacetMotionInputs : Prop :=
  ∃ H ≥ 0, ∃ᶠ B in atTop, ∃ (s : Seed.Plan d.s.β) (m : Method s.setup),
    d.s.β ≤ 10*s.δ ∧ s.δ ≤ d.s.β ∧ Nonempty (Alarm.Family m) ∧ 103 < m.H ∧
    m.ReadyBasis φ (2+1) B ∧ |m.badRate|+12 ≤ H ∧
    ∃ᶠ l in atTop, FacetRuns φ W u d s m B (rateAt l)

def FacetMotionFamily : Prop :=
  ∃ ρ > 0, ∃ᶠ β in 𝓝[>] (0:ℝ),
    ∃ (α : ℝ) (d : LocalPlan (α/2)),
      d.s.β = β ∧ 63 ≤ d.power ∧ ρ ≤ α ∧ 20*α ≤ 1 ∧ FacetMotionInputs φ W u d

variable {φ W u d}

theorem FacetMotionInputs.operator (h : FacetMotionInputs φ W u d)
    (hu : d.s.β ≤ 1/100000000) (hT : TalentiSharpSobolev4) :
    OperatorMotionInputs φ W u d := by
  obtain ⟨H,hH,h⟩ := h
  refine ⟨H,hH,(h.and_eventually ((Alarm.OffBall.clipping W φ hH).and
    ((Alarm.OffBall.clipping W φ (by norm_num : (0:ℝ) ≤ 64)).and
      (eventually_gt_atTop (0:ℝ))))).mono ?_⟩
  rintro B ⟨⟨s,m,hd,hδ,⟨g⟩,hh,ha,hclip,ht⟩,hc,hc₀,hb⟩
  have hh₀ : Alarm.OffBall.Clipping W φ (|m.badRate|+12) B := by
    obtain ⟨T,ht'⟩ := hc
    exact ⟨T,fun i hi hg => (ht' i hi hg).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by linarith only [hclip]) i.length_pos.le))⟩
  exact ⟨s,m,hd,hδ,⟨g⟩,hh,ha,hclip,
    ht.mono fun _ hr => hr.operator g hh hb hδ hu hT ha.normalized hc₀ hh₀⟩

theorem FacetMotionFamily.operator (h : FacetMotionFamily φ W u) (hT : TalentiSharpSobolev4) :
    OperatorMotionFamily φ W u := by
  obtain ⟨ρ,hρ,hh⟩ := h
  have he : ∀ᶠ β in 𝓝[>] (0:ℝ), β ≤ 1/100000000 :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (ge_mem_nhds (by norm_num : (0:ℝ) < 1/100000000))
  refine ⟨ρ,hρ,(hh.and_eventually he).mono ?_⟩
  rintro β ⟨⟨α,d,rfl,hp,hs,hr,h⟩,hu⟩
  exact ⟨α,d,rfl,hp,hs,hr,h.operator hu hT⟩

end Critical.Trajectory.Chart

namespace Critical
open PAM4D FixedMass MeasureTheory Filter Topology Readout
open scoped FixedMass
local instance facetChartResultTopInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 320000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) (u : ℝ)


variable {φ W u} [StandardBorelSpace Ω] [Nonempty Ω]

theorem theorem_1_1_facet_motion (hT : TalentiSharpSobolev4)
    (h : Trajectory.Chart.FacetMotionFamily φ W u) : Theorem11 φ W u :=
  theorem_1_1_operator_motion hT (h.operator hT)

theorem critical_window_facet_motion (hT : TalentiSharpSobolev4)
    (h : Trajectory.Chart.FacetMotionFamily φ W u) :
    ∃! ν : ℝ → Law, KernelFamily φ W u ν := (theorem_1_1_facet_motion hT h).family

theorem theorem_1_1_from_facet_motion {Y : Type*} [MeasurableSpace Y]
    {Q : ProbabilityMeasure Y} (V : WhiteNoiseLaw (volume : Measure UnitTorus) (Q : Measure Y))
    (hT : TalentiSharpSobolev4) (h : Trajectory.Chart.FacetMotionFamily φ W u) :
    Theorem11 φ V u := (theorem_1_1_facet_motion hT h).change_noise V

end Critical


