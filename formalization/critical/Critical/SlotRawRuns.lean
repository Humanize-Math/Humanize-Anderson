import Critical.SlotHeatRuns
import Critical.TransitArcPrefixRawBounds

noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

  (u : ℝ) {α ρ B : ℝ} (d : LocalPlan (α/2))
  (s : Seed.Plan d.s.β) (m : Method s.setup)

open Method.MeanPath Method.Vary



variable [StandardBorelSpace Ω] [Nonempty Ω]

variable {γ κ : ℝ} {q : Seed.Plan γ} (e : Method q.setup)


def SlotRawTests (B J V γ R T c κ : ℝ) : Prop :=
  (∀ᶠ N in atTop, Batch.VisitSigned W φ m B J V γ N c κ) ∧
  ∃ δ ξ, 0 < δ ∧ δ < 1/200 ∧ 0 < ξ ∧ 2*ξ+δ < 1/2 ∧
    Batch.PrefixRawBounds W φ m B γ R T δ ξ

def SlotRawRuns (B γ κ : ℝ) (hu : d.s.β ≤ 1/100000000) : Prop :=
  ∃ᶠ R in atTop, ∃ᶠ T in atTop,
    SlotRunsWith φ W d s m B κ hu
      (fun J V r => SlotRawTests φ W d s m B J V γ R T r.c κ)

variable {φ W d s m}
open Alarm.Selection

theorem SlotRawRuns.sections {H : ℝ} (hc : Calibrated φ W d s m B H)
    (hB : 0 < B) (hT : TalentiSharpSobolev4) (hβ : 2*d.s.β ≤ 1/100000000)
    (h : Alarm.OffBall.Clipping W φ H B) (hwide : Alarm.OffBall.Clipping W φ (2*H) B)
    (hdeep : Alarm.OffBall.Clipping W φ (128*H) B)
    (hjets : Gauge.Board.DecisionJets W φ m B) (hwidth : Gauge.Board.SensorLayout W φ m B)
    (hhalf : Alarm.OffBall.Clipping W φ H (B/2)) (h₁ : Alarm.OffBall.Clipping W φ 64 B)
    (h₂ : SeedRange φ (Seed.copy W 0) d.s.β 2 B)
    (h₃ : SeedRange φ (Seed.copy W 0) (d.s.β/2) 2 B)
    (h₄ : SeedRange φ (Seed.copy W 0) (2*d.s.β) 2 B)
    (hclip : Alarm.OffBall.Clipping W φ (Gauge.crudePrice m.half+2) (B/2))
    (hp : Screens W φ m.half 2 B (Gauge.crudePrice m.half + 13))
    (hb : 40*d.s.β ≤ κ) (hk : 0 < κ) (hk' : 400000*κ ≤ γ) (hu : γ ≤ 1/1000)
    {ht : d.s.β ≤ 1/100000000} (hs : SlotRawRuns φ W d s m B γ κ ht) :
    PulseSectionRuns φ W d s m B κ ht := by
  obtain ⟨g⟩ := hc.family
  have hh : 103 < m.H := by rw [hc.score]; norm_num
  have hg := gate_gauges m hc.step h₂
  have hg' := gate_gauges m.half (show d.s.β/2 ≤ 10*s.half.δ by
    exact (half_le_self s.beta.le).trans hc.step) h₃
  have hcores := Gauge.half_cores g hh hB hc.gap.le ht hT hp
  have hrare : Alarm.OffBall.Clipping W φ (|m.badRate|+12) B := by
    obtain ⟨T,ht'⟩ := h
    exact ⟨T,fun i hi hg => (ht' i hi hg).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by linarith only [hc.price,Gauge.crudePrice_ge m]) i.length_pos.le))⟩
  have hw := Gauge.full_windows W φ m g hc.basis.normalized hh hB hc.gap.le ht hT h₁ hrare
  obtain ⟨R,hR,hr,hposR⟩ := (hs.and_eventually (hw.and (eventually_gt_atTop (0:ℝ)))).exists
  obtain ⟨T,hT',hw',hposT⟩ := (hR.and_eventually (hr.and (eventually_gt_atTop (0:ℝ)))).exists
  have hw₀ := Batch.section_windows hg' hw'
  have hdir := (hT'.direction hc hwide h₁ hhalf hdeep hjets hwidth hB hT hg).pulse hc hB hT hg
  refine (hdir.and_eventually (hcores.and ((eventually_ge_atTop (0:ℝ)).and
    (eventually_ge_atTop (2*R))))).mono ?_
  rintro V ⟨⟨hV,hJ⟩,hv,hpos,hVR⟩
  have hEdge := Gauge.edge_ranges W φ m.half hB g.half h₁ hT hh
    (by change s.δ ≤ 4*(d.s.β/2); linarith only [hc.gap,s.beta]) (by linarith only [ht]) hg' V
  have hmass := hV.mass_windows ht hclip hcores hEdge hposR hVR hposT
  obtain ⟨U,hm⟩ := (hc.mass_comparisons hB hT hβ h h₁ h₂ h₃ h₄
    hclip hp hb hk hk' hu V).exists
  refine ⟨hV,(hJ.and_eventually (hm.and (hv.and (hw₀.and (hw'.and (eventually_gt_atTop T)))))).mono ?_⟩
  rintro J ⟨hJ,hf,hcore,hwin,⟨_,A,_,_,ha⟩,hj'⟩ K₀ δ₀ hδ
  have hj := hposT.trans hj'
  obtain ⟨C,K,δ,c,hK,hd,hc',hC,hC',hK',hd',hd₀,hr,hr',hm',htest⟩ := hJ K₀ δ₀ hδ
  obtain ⟨hmove,δ₁,ξ,hδ₁,hδ₂,hξ₀,hξ,hprofiles⟩ := htest
  obtain ⟨D,K₁,C₁,hpc⟩ := Gauge.profile_constants (d.s.β/2)
  have hmom := hprofiles.promote hξ₀ hδ₂ hξ (Gauge.crudePrice_history m.half)
    hclip hcores (by linarith only [hb,hk,hk']) (by linarith only [hu]) hmass hposT
  have hmode := (hmom.promote hmass hposT).modes hpc hδ₁ hδ₂
  have hamp := hpc.ample
  have hD := hpc.control.positive
  have hK₁ : 1 ≤ K₁ := by linarith only [hamp.long]
  have hsides := hmode.bounds hmass hB hposT (by linarith only [hb,hk,hk'])
    (by linarith only [hu]) hamp hδ₁ (by linarith only [hδ₂]) hD hpc.range hξ₀ (by linarith only [hξ,hδ₁])
  have hbounds := hsides.sides hposT hj' (by linarith only [hu] : γ ≤ 1/4)
    hK₁ hD hξ (A:=A) (fun d => (ha d).mono fun _ hz => hz.2) hf
  have hcoord : Batch.SectionEstimates W φ m B J V γ R T c κ :=
    ⟨hmove,K₁,δ₁,hK₁,hδ₁,hbounds⟩
  have hstrip := Batch.strip_ranges m hg' hj
    (show 2*d.s.β ≤ γ by linarith only [hb,hk,hk']) (by linarith only [hu] : γ ≤ 1/4)
  refine ⟨C,K,δ,c,hK,hd,hc',hC,hC',hK',hd',hd₀,hr,hr',hm',
    hcoord.control hwin (by linarith only [hVR,hpos]) hk hstrip hf ?_⟩
  filter_upwards [Batch.visit_rates m hg hg' hpos ht hcore hclip
    (show 4*d.s.β ≤ γ by linarith only [hb,hk,hk']) (by linarith only [hu]) hk
    (by linarith only [hu,hk',hk])] with N hN
  exact hN hK hd hc' C

end Critical.Trajectory.Chart
