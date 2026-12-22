import Critical.VisitPreparation
import Critical.TransitArcVisitSweep

noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1350000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

  (u : ℝ) {α ρ B : ℝ} (d : LocalPlan (α/2))
  (s : Seed.Plan d.s.β) (m : Method s.setup)

open Method.MeanPath Method.Vary



variable [StandardBorelSpace Ω] [Nonempty Ω]

variable {γ κ : ℝ} {q : Seed.Plan γ} (e : Method q.setup)



variable {φ W d s m}
open Alarm.Selection

theorem VisitPreparation.sweeps (h : VisitPreparation φ W d s m B)
    (hb : 8*d.s.β ≤ γ) (hu : γ ≤ 1/1000) (hk : 0 < κ) (hk' : 400000*κ ≤ γ) :
    VisitSweeps φ W d s m B γ κ := by
  obtain ⟨hg,hclip,hclip',h⟩ := h
  filter_upwards [h,eventually_ge_atTop (1:ℝ)] with V hV hv
  filter_upwards [hV,eventually_gt_atTop (0:ℝ)] with J hJ hj
  obtain ⟨htrip,hcore,hsite⟩ := hJ
  intro C K₀ K₁ K₂ c
  filter_upwards [Batch.visit_ready m C c hj hv hb hu hk hk' hg htrip hcore hclip hclip' hsite]
    with M hr
  intro n A θ E w g hactive hn ha hP hcover _ hg hreg _ b hctrl hstage k h₀ X hx v hv hkin hlo hhi hc hs
  exact Batch.sweep_allowed b hreg h₀ hr hcover hactive hn ha hP hg hx hv hkin hlo hhi hc hctrl hstage hs

variable (φ W)

/-- Only fixed-grid and varying-grid tests remain at the candidate. -/
def GridEstimates {α b β : ℝ} (p : Parameters α b β) (κ : ℝ) : Prop :=
  ∀ᶠ B in atTop, ∃ l : Alarm.Direct.List, ∃ᶠ n in atTop,
    SlotInputs φ W p.readout (p.heatSeed φ W B) (p.heatCandidate φ W B l n) B κ p.tiny

variable {φ W}

theorem GridEstimates.slots {α b β : ℝ} {p : Parameters α b β}
    (h : GridEstimates φ W p κ) (hT : TalentiSharpSobolev4)
    (hb : 8*β ≤ γ) (hu : γ ≤ 1/1000) (hk : 0 < κ) (hk' : 400000*κ ≤ γ) :
    SlotEstimates φ W p γ κ := by
  let H := max 0 (p.completeCost φ)
  have hH : 0 ≤ H := le_max_left _ _
  have hh : ∀ᶠ B in atTop, Alarm.OffBall.Clipping W φ H (B/2) :=
    ((tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop).atTop_div_const (by norm_num : (0:ℝ) < 2)).eventually
      (Alarm.OffBall.clipping W φ hH)
  filter_upwards [h,hh,Alarm.OffBall.clipping W φ hH,
    Alarm.OffBall.clipping W φ (by norm_num : (0:ℝ) ≤ 64),
    seed_range (β:=β) φ (Seed.copy W 0) (by norm_num : (0:ℝ) ≤ 2),
    seed_range (β:=β/2) φ (Seed.copy W 0) (by norm_num : (0:ℝ) ≤ 2),
    seed_range (β:=β/2/2) φ (Seed.copy W 0) (by norm_num : (0:ℝ) ≤ 2),
    eventually_gt_atTop (0:ℝ)] with B hB hhalf hclip h₁ h₂ h₃ h₄ hpos
  obtain ⟨l,hl⟩ := hB
  refine ⟨l,(hl.and_eventually (calibrated_heat φ W p hT
    (show p.completeCost φ ≤ H from le_max_right _ _) hpos l)).mono ?_⟩
  rintro n ⟨hr,hc,hm,hs,_,hp,_⟩
  have hg := gate_gauges (p.heatCandidate φ W B l n) hc.step h₂
  have hv := visit_preparation p.tiny hc hpos hT h₁ hclip hhalf hg h₃ h₄ hm hs hp
  exact ⟨hr,hv.sweeps hb hu hk hk'⟩

end Critical.Trajectory.Chart
