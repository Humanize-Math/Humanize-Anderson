import Critical.SlotRawEstimates
import Critical.SensorRuns
import Critical.SpanRuns

noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance sensorMotionInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



def RowSensorRuns (B γ κ : ℝ) (hu : d.s.β ≤ 1/100000000) : Prop :=
  ∃ᶠ R in atTop, ∃ᶠ T in atTop,
    RowSensorRunsWith φ W d s m B κ hu
      (fun J V r => SpanTests φ W d s m B J V γ R T r.c κ)

def SensorEstimates {α b β : ℝ} (p : Parameters α b β) (γ κ : ℝ) : Prop :=
  ∀ᶠ B in atTop, ∃ l : Alarm.Direct.List, ∃ᶠ n in atTop,
    RowSensorRuns φ W p.readout (p.heatSeed φ W B) (p.heatCandidate φ W B l n)
      B γ κ p.tiny

def RowSensorMotionFamily : Prop :=
  ∃ α b γ, 10*α ≤ Critical.Budget.tau Critical.Budget.a ∧ γ ≤ (1:ℝ)/1000 ∧
    ∃ κ > 0, 400000*κ ≤ γ ∧ ∃ᶠ β in 𝓝[>] (0:ℝ),
      ∃ p : Parameters α b β, SensorEstimates φ W p γ κ

variable {φ W d s m}

theorem RowSensorRunsWith.refine_finish {hu : d.s.β ≤ 1/100000000} {κ : ℝ}
    {f g : ℝ → ℝ → Rules → Prop} (h : RowSensorRunsWith φ W d s m B κ hu f)
    (hf : ∀ J V r, f J V r → g J V r) :
    RowSensorRunsWith φ W d s m B κ hu g := by
  refine h.mono ?_
  rintro V ⟨hv,hJ⟩
  refine ⟨hv,hJ.mono ?_⟩
  intro J hj K₀ δ₀ hδ
  obtain ⟨C,K,δ,c,hK,hd,hc,hC,hC',hK',hd',hd₀,hr,hr',hm,htest⟩ := hj K₀ δ₀ hδ
  exact ⟨C,K,δ,c,hK,hd,hc,hC,hC',hK',hd',hd₀,hr,hr',hm,hf _ _ _ htest⟩

theorem RowSensorRuns.slot {γ κ u H K : ℝ} {hu : d.s.β ≤ 1/100000000}
    (h : RowSensorRuns φ W d s m B γ κ hu)
    (hc : Calibrated φ W d s m B H) (hB : 0 < B) (hT : TalentiSharpSobolev4)
    (hg : ∀ᶠ N in atTop, Nonempty (Gauge W φ m B N))
    (hw : Gauge.Board.SensorSetup W φ m B K u) (hs : Gauge.Board.RestartCover W φ m B K) :
    d.s.β < γ → γ ≤ 1/1000 → SlotRawRuns φ W d s m B γ κ hu := by
  intro hγ hu'
  refine h.mono fun R hR => (hR.and_eventually (eventually_gt_atTop (0:ℝ))).mono ?_
  rintro T ⟨h₀,hpos⟩
  refine RowSensorRunsWith.slot ?_ hc hB hT hg hw hs
  apply h₀.refine_finish
  rintro J V r ⟨hm,δ,ξ,hδ,hδ',hξ,hξ',hb⟩
  have he := hb.raw hc.family.some hB hT hξ (by linarith only [hξ',hδ]) hδ' hγ hu' hpos
  exact ⟨hm,δ,ξ,hδ,hδ',hξ,hξ',he⟩

theorem SensorEstimates.slot {α b β γ κ : ℝ} {p : Parameters α b β}
    (h : SensorEstimates φ W p γ κ)
    (hT : TalentiSharpSobolev4) (hγ : β < γ) (hu : γ ≤ 1/1000) :
    SlotRawEstimates φ W p γ κ := by
  filter_upwards [h,p.sensorSetup φ W,p.restart_cover φ W hT,
    seed_range (β:=β) φ (Seed.copy W 0) (by norm_num : (0:ℝ) ≤ 2),
    eventually_gt_atTop (0:ℝ)] with B hB hs hp he hpos
  obtain ⟨l,hl⟩ := hB
  refine ⟨l,(hl.and_eventually ((calibrated_heat φ W p hT le_rfl hpos l).and (hp l))).mono ?_⟩
  rintro n ⟨hr,⟨hc,_⟩,ht⟩
  have hg := gate_gauges (p.heatCandidate φ W B l n) hc.step he
  exact hr.slot hc hpos hT hg (hs l n) ht hγ hu

theorem RowSensorMotionFamily.slot (h : RowSensorMotionFamily φ W) (hT : TalentiSharpSobolev4) :
    SlotRawMotionFamily φ W := by
  obtain ⟨α,b,γ,hα,hu,κ,hk,hk',hh⟩ := h
  have hs : ∀ᶠ β in 𝓝[>] (0:ℝ), β < γ :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (gt_mem_nhds (by linarith only [hk,hk']))
  refine ⟨α,b,γ,hα,hu,κ,hk,hk',(hh.and_eventually hs).mono ?_⟩
  rintro β ⟨⟨p,hp⟩,hb⟩
  exact ⟨p,hp.slot hT hb hu⟩

end Critical.Trajectory.Chart
