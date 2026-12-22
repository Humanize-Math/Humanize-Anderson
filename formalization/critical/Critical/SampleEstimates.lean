import Critical.SampleRuns
import Critical.ScoreHeatReadable

noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance rsSampleMotionInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


def SampleMotionFamily : Prop :=
  ∃ α b γ, ∃ e : Parameters α b γ, 10*α ≤ Critical.Budget.tau Critical.Budget.a ∧
    ∃ κ > 0, 400000*κ ≤ γ ∧ ∃ᶠ β in 𝓝[>] (0:ℝ),
      ∃ p : Parameters α b β, SampleEstimates φ W p e κ

variable {φ W}

theorem SampleEstimates.filtered {α b β γ κ : ℝ} {p : Parameters α b β}
    {e : Parameters α b γ} (h : SampleEstimates φ W p e κ)
    (hT : TalentiSharpSobolev4) (hβ : 2*β ≤ 1/100000000)
    (hb : 40*β ≤ κ) (hk : 0 < κ) (hk' : 400000*κ ≤ γ) :
    FilteredEstimates φ W p e κ := by
  obtain ⟨H,hH,hprice⟩ := ((eventually_ge_atTop (0:ℝ)).and
    (eventually_ge_atTop (p.completeCost φ))).exists
  have hh : ∀ᶠ B in atTop, Alarm.OffBall.Clipping W φ H (B/2) :=
    ((tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop).atTop_div_const (by norm_num : (0:ℝ) < 2)).eventually
      (Alarm.OffBall.clipping W φ hH)
  filter_upwards [h,hh,Alarm.OffBall.clipping W φ hH,
    Alarm.OffBall.clipping W φ (by norm_num : (0:ℝ) ≤ 64),
    seed_range (β:=β) φ (Seed.copy W 0) (by norm_num : (0:ℝ) ≤ 2),
    seed_range (β:=β/2) φ (Seed.copy W 0) (by norm_num : (0:ℝ) ≤ 2),
    seed_range (β:=2*β) φ (Seed.copy W 0) (by norm_num : (0:ℝ) ≤ 2),
    eventually_gt_atTop (0:ℝ)] with B hB hhalf h₀ h₁ h₂ h₃ h₄ hpos hoff
  obtain ⟨l,hl⟩ := hB hoff
  refine ⟨l,(hl.and_eventually (calibrated_heat φ W p hT hprice hpos l)).mono ?_⟩
  rintro n ⟨⟨l',n',hr⟩,hc,_,hs,_,hp,_⟩
  exact ⟨l',n',hr.filtered hc hpos hT hβ h₀ h₁ h₂ h₃ h₄ (hs.clipping hhalf) hp hb hk hk'
    (by linarith only [e.tiny]) (Gauge.heat_windows W φ e hpos hT l' n')⟩

theorem SampleMotionFamily.filtered (h : SampleMotionFamily φ W) (hT : TalentiSharpSobolev4) :
    ∃ α b γ, ∃ e : Parameters α b γ, 10*α ≤ Critical.Budget.tau Critical.Budget.a ∧
      ∃ κ > 0, ∃ᶠ β in 𝓝[>] (0:ℝ), ∃ p : Parameters α b β, FilteredEstimates φ W p e κ := by
  obtain ⟨α,b,γ,e,hα,κ,hk,hk',hh⟩ := h
  have hs : ∀ᶠ β in 𝓝[>] (0:ℝ), β ≤ κ/40 :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (ge_mem_nhds (by positivity))
  have hs' : ∀ᶠ β in 𝓝[>] (0:ℝ), β ≤ 1/200000000 :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (ge_mem_nhds (by norm_num))
  refine ⟨α,b,γ,e,hα,κ,hk,(hh.and_eventually (hs.and hs')).mono ?_⟩
  rintro β ⟨⟨p,hp⟩,hb,hβ⟩
  exact ⟨p,hp.filtered hT (by linarith only [hβ]) (by linarith only [hb]) hk hk'⟩

end Critical.Trajectory.Chart
