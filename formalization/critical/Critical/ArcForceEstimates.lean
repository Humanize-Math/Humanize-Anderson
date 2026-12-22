import Critical.ArcForceRuns
import Critical.ScoreHeatReadable

noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance arcForceMotionInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



def ArcForceEstimates {α b β : ℝ} (p : Parameters α b β) (γ κ : ℝ) : Prop :=
  ∀ᶠ B in atTop, ∃ l : Alarm.Direct.List, ∃ᶠ n in atTop,
    ArcForceRuns φ W p.readout (p.heatSeed φ W B) (p.heatCandidate φ W B l n) B γ κ p.tiny

def ArcForceMotionFamily : Prop :=
  ∃ α b γ, 10*α ≤ Critical.Budget.tau Critical.Budget.a ∧ γ ≤ (1:ℝ)/1000 ∧
    ∃ κ > 0, 400000*κ ≤ γ ∧ ∃ᶠ β in 𝓝[>] (0:ℝ),
      ∃ p : Parameters α b β, ArcForceEstimates φ W p γ κ

variable {φ W}

theorem ArcForceEstimates.sections {α b β γ κ : ℝ} {p : Parameters α b β}
    (h : ArcForceEstimates φ W p γ κ)
    (hT : TalentiSharpSobolev4) (hβ : 2*β ≤ 1/100000000)
    (hb : 40*β ≤ κ) (hk : 0 < κ) (hk' : 400000*κ ≤ γ) (hu : γ ≤ 1/1000) :
    PulseSectionMotionEstimates φ W p κ := by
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
    eventually_gt_atTop (0:ℝ)] with B hB hhalf h₀ h₁ h₂ h₃ h₄ hpos
  obtain ⟨l,hl⟩ := hB
  refine ⟨l,(hl.and_eventually (calibrated_heat φ W p hT hprice hpos l)).mono ?_⟩
  rintro n ⟨hr,hc,_,hs,_,hp,_⟩
  have hγ : β < γ := by linarith only [hb,hk,hk']
  have hr' := hr.rows hc (by linarith only [hk,hk']) hu
  have he := hr'.span hc hpos hT h₁ h₃ (hs.clipping hhalf) hp hγ.le (by linarith only [hu])
  have h₅ := he.raw hc hpos hT hγ hu
  exact h₅.sections hc hpos hT hβ h₀ h₁ h₂ h₃ h₄ (hs.clipping hhalf) hp hb hk hk' hu

theorem ArcForceMotionFamily.sections (h : ArcForceMotionFamily φ W) (hT : TalentiSharpSobolev4) :
    ∃ α b, 10*α ≤ Critical.Budget.tau Critical.Budget.a ∧
      ∃ κ > 0, ∃ᶠ β in 𝓝[>] (0:ℝ), 8000000*(β/2) < 3*κ ∧
        ∃ p : Parameters α b β, PulseSectionMotionEstimates φ W p κ := by
  obtain ⟨α,b,γ,hα,hu,κ,hk,hk',hh⟩ := h
  have hs : ∀ᶠ β in 𝓝[>] (0:ℝ), β ≤ κ/4000000 :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (ge_mem_nhds (by positivity))
  have hs' : ∀ᶠ β in 𝓝[>] (0:ℝ), β ≤ 1/200000000 :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (ge_mem_nhds (by norm_num))
  refine ⟨α,b,hα,κ,hk,(hh.and_eventually (hs.and hs')).mono ?_⟩
  rintro β ⟨⟨p,hp⟩,hb,hβ⟩
  exact ⟨by linarith only [hb,hk],p,hp.sections hT (by linarith only [hβ])
    (by linarith only [hb,hk]) hk hk' hu⟩

end Critical.Trajectory.Chart
