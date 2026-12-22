import Critical.SlotInputs

noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance slotVisitInputsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def SlotEstimates {α b β : ℝ} (p : Parameters α b β) (γ κ : ℝ) : Prop :=
  ∀ᶠ B in atTop, ∃ l : Alarm.Direct.List, ∃ᶠ n in atTop,
    let d := p.readout
    let s := p.heatSeed φ W B
    let m := p.heatCandidate φ W B l n
    SlotInputs φ W d s m B κ p.tiny ∧ VisitSweeps φ W d s m B γ κ

def SlotFamily : Prop :=
  ∃ α b γ, 10*α ≤ Critical.Budget.tau Critical.Budget.a ∧ γ ≤ (1:ℝ)/1000 ∧
    ∃ κ > 0, 400000*κ ≤ γ ∧ ∃ᶠ β in 𝓝[>] (0:ℝ),
      ∃ p : Parameters α b β, SlotEstimates φ W p γ κ

variable {φ W}

theorem SlotEstimates.tested {α b β γ κ : ℝ} {p : Parameters α b β}
    (h : SlotEstimates φ W p γ κ)
    (hwin : HalfWindows φ W p) (hT : TalentiSharpSobolev4) (hβ : 2*β ≤ 1/100000000)
    (hb : 40*β ≤ κ) (hk : 0 < κ) (hk' : 400000*κ ≤ γ) (hu : γ ≤ 1/1000) :
    10*α ≤ Critical.Budget.tau Critical.Budget.a → 8000000*(β/2) < 3*κ →
    TestedEstimates φ W p := by
  intro hα hκ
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
  exact ⟨_,hsec.runs hc hpos hT h₁ hhalf hg h₃ hq hm hs hs₂ hk hκ hv⟩

end Critical.Trajectory.Chart
