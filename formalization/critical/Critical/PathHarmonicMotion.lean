import Critical.PathAnnularMotion
import Critical.HarmonicRuns

noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance rsHarmonicChartMotionInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def HarmonicEstimates {α b β γ : ℝ} (p : Parameters α b β) (e : Parameters α b γ)
    (κ : ℝ) : Prop :=
  ∀ᶠ B in atTop, Seed.OffNodes γ γ B →
    ∃ l : Alarm.Direct.List, ∃ᶠ n in atTop, ∃ l' : Alarm.Direct.List, ∃ n' : ℕ,
      HarmonicRuns φ W p.readout (p.heatSeed φ W B) (p.heatCandidate φ W B l n)
        (e.heatCandidate φ W B l' n') B κ p.tiny

def HarmonicMotionFamily : Prop :=
  ∃ α b γ, ∃ e : Parameters α b γ, 10*α ≤ Critical.Budget.tau Critical.Budget.a ∧
    ∃ κ > 0, ∃ᶠ β in 𝓝[>] (0:ℝ), ∃ p : Parameters α b β, HarmonicEstimates φ W p e κ

variable {φ W}


theorem HarmonicEstimates.annular {α b β γ κ : ℝ} {p : Parameters α b β}
    {e : Parameters α b γ} (h : HarmonicEstimates φ W p e κ)
    (hT : TalentiSharpSobolev4) (hβ : 2*β ≤ γ) (hκ : 0 < κ) :
    AnnularEstimates φ W p e κ := by
  filter_upwards [h,seed_range (β:=β/2) φ (Seed.copy W 0) (by norm_num : (0:ℝ) ≤ 2),
    eventually_gt_atTop (0:ℝ)] with B hB hseed hb hoff
  obtain ⟨l,hl⟩ := hB hoff
  refine ⟨l,(hl.and_eventually (calibrated_heat φ W p hT le_rfl hb l)).mono ?_⟩
  rintro n ⟨⟨l',n',hr⟩,hc,_⟩
  let m := p.heatCandidate φ W B l n
  let s := p.heatSeed φ W B
  have hg := gate_gauges m.half (show β/2 ≤ 10*s.half.δ by
    exact (half_le_self s.beta.le).trans hc.step) hseed
  exact ⟨l',n',hr.annular hg hβ (by linarith only [e.tiny]) hκ⟩

theorem HarmonicMotionFamily.annular (h : HarmonicMotionFamily φ W) (hT : TalentiSharpSobolev4) :
    AnnularMotionFamily φ W := by
  obtain ⟨α,b,γ,e,hα,κ,hk,hh⟩ := h
  have hs : ∀ᶠ β in 𝓝[>] (0:ℝ), β ≤ γ/2 :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (ge_mem_nhds (half_pos e.positive))
  refine ⟨α,b,γ,e,hα,κ,hk,(hh.and_eventually hs).mono ?_⟩
  rintro β ⟨⟨p,hp⟩,hb⟩
  exact ⟨p,hp.annular hT (by linarith only [hb]) hk⟩

end Critical.Trajectory.Chart

namespace Critical
open PAM4D FixedMass MeasureTheory Readout
open scoped FixedMass
attribute [local instance] Critical.fourier_separable

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  [StandardBorelSpace Ω] [Nonempty Ω]

theorem theorem_1_1_harmonic_motion (hT : TalentiSharpSobolev4)
    (h : Trajectory.Chart.HarmonicMotionFamily φ W) (u : ℝ) :
    Theorem11 φ W u :=
  theorem_1_1_annular_motion hT (h.annular hT) u

theorem critical_window_harmonic_motion (hT : TalentiSharpSobolev4)
    (h : Trajectory.Chart.HarmonicMotionFamily φ W) (u : ℝ) :
    ∃! ν : ℝ → Law, KernelFamily φ W u ν :=
  (theorem_1_1_harmonic_motion hT h u).family

theorem theorem_1_1_from_harmonic_motion {Y : Type*} [MeasurableSpace Y]
    {Q : ProbabilityMeasure Y} (V : WhiteNoiseLaw (volume : Measure UnitTorus) (Q : Measure Y))
    (hT : TalentiSharpSobolev4) (h : Trajectory.Chart.HarmonicMotionFamily φ W) (u : ℝ) :
    Theorem11 φ V u := (theorem_1_1_harmonic_motion hT h u).change_noise V

end Critical
