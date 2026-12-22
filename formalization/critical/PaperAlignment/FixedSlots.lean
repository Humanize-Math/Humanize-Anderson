import Critical.SlotEstimates
import Critical.PathSlotEstimates
import PaperAlignment.FixedRuns

noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance fixedSlotsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1550000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

  (u : ℝ) {α ρ B : ℝ} (d : LocalPlan (α/2))
  (s : Seed.Plan d.s.β) (m : Method s.setup)

open Method.MeanPath Method.Vary

open Alarm.Selection

variable [StandardBorelSpace Ω] [Nonempty Ω]

def ReferenceEstimates {α ρ β : ℝ} (p : Parameters α ρ β) : Prop :=
  10*α ≤ Critical.Budget.tau Critical.Budget.a ∧
  ∃ᶠ B in atTop, ∃ l : Alarm.Direct.List, ∃ᶠ n in atTop,
    ∃ G, ReferenceRuns φ W p.readout (p.heatSeed φ W B) (p.heatCandidate φ W B l n) G B p.tiny

def ReferenceMotion : Prop :=
  ∃ α b, ∃ᶠ β in 𝓝[>] (0:ℝ), ∃ p : Parameters α b β, ReferenceEstimates φ W p

variable {φ W}

theorem SlotEstimates.reference {α b β γ κ : ℝ} {p : Parameters α b β}
    (h : SlotEstimates φ W p γ κ)
    (hwin : HalfWindows φ W p) (hT : TalentiSharpSobolev4) (hβ : 2*β ≤ 1/100000000)
    (hb : 40*β ≤ κ) (hk : 0 < κ) (hk' : 400000*κ ≤ γ) (hu : γ ≤ 1/1000) :
    10*α ≤ Critical.Budget.tau Critical.Budget.a → 8000000*(β/2) < 3*κ →
    ReferenceEstimates φ W p := by
  intro hα _hκ
  obtain ⟨H,hH,hprice⟩ := ((eventually_ge_atTop (0:ℝ)).and
    (eventually_ge_atTop (p.completeCost φ))).exists
  have hh : ∀ᶠ B in atTop, Alarm.OffBall.Clipping W φ H (B/2) :=
    ((tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop).atTop_div_const (by norm_num : (0:ℝ) < 2)).eventually
      (Alarm.OffBall.clipping W φ hH)
  refine ⟨hα,Filter.Eventually.frequently ?_⟩
  filter_upwards [h,hwin,p.sensorSetup φ W,
    Alarm.OffBall.clipping W φ (show 0 ≤ 2*H by positivity),
    Alarm.OffBall.clipping W φ (show 0 ≤ 128*H by positivity),
    hh,Alarm.OffBall.clipping W φ hH,
    Alarm.OffBall.clipping W φ (by norm_num : (0:ℝ) ≤ 64),
    seed_range (β:=β) φ (Seed.copy W 0) (by norm_num : (0:ℝ) ≤ 2),
    seed_range (β:=β/2) φ (Seed.copy W 0) (by norm_num : (0:ℝ) ≤ 2),
    seed_range (β:=β/2/2) φ (Seed.copy W 0) (by norm_num : (0:ℝ) ≤ 2),
    seed_range (β:=2*β) φ (Seed.copy W 0) (by norm_num : (0:ℝ) ≤ 2),
    eventually_gt_atTop (0:ℝ)] with B hB hwin hw hclip hdeep hhalf h₀ h₁ h₂ h₃ hq h₄ hpos
  obtain ⟨l,hl⟩ := hB
  refine ⟨l,(hl.and_eventually ((calibrated_heat φ W p hT hprice hpos l).and
    (hwin l))).mono ?_⟩
  rintro n ⟨⟨hr,hv⟩,⟨hc,hm,hs,hs₂,hp,_⟩,hwin⟩
  have hg := gate_gauges (p.heatCandidate φ W B l n) hc.step h₂
  have hd := hr.directions hc hpos hT hg (hw l n) hclip h₁ hhalf hdeep
  have hsec := hd.sections hc hpos hT hβ h₀ h₁ h₂ h₃ h₄ (hs.clipping hhalf) hp hb hk hk' hu
    (by norm_num : (0:ℝ) < 1/100000) le_rfl hwin
  obtain ⟨g⟩ := hc.family
  have hh : 103 < (p.heatCandidate φ W B l n).H := by rw [hc.score]; norm_num
  have hr₀ := hm.readable hpos g h₀ hT hh (hc.gap.le.trans
    (le_mul_of_one_le_left (p.heatSeed φ W B).beta.le (by norm_num)))
    p.tiny hg hhalf
  exact ⟨_,hsec.reference_runs hc hpos hT h₁ hhalf hg h₃ hq hm hs hs₂ hr₀ hv⟩

theorem SlotFamily.reference (h : SlotFamily φ W) (hT : TalentiSharpSobolev4) :
    ReferenceMotion φ W := by
  obtain ⟨α,b,γ,hα,hu,κ,hk,hk',hh⟩ := h
  have hs : ∀ᶠ β in 𝓝[>] (0:ℝ), β ≤ κ/4000000 :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (ge_mem_nhds (by positivity))
  have hs' : ∀ᶠ β in 𝓝[>] (0:ℝ), β ≤ 1/200000000 :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (ge_mem_nhds (by norm_num))
  refine ⟨α,b,(hh.and_eventually (hs.and hs')).mono ?_⟩
  rintro β ⟨⟨p,hp⟩,hb,hβ⟩
  exact ⟨p,hp.reference (half_windows p hT) hT (by linarith only [hβ])
    (by linarith only [hb,hk]) hk hk' hu hα (by linarith only [hb,hk])⟩

end Critical.Trajectory.Chart
