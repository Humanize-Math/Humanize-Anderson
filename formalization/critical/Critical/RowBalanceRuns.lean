import Critical.SpanRuns
import Critical.TransitArcPrefixRowBounds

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


def RowBalanceTests (B J V γ R T c κ : ℝ) : Prop :=
  (∀ᶠ N in atTop, Batch.VisitSigned W φ m B J V γ N c κ) ∧
  ∃ δ ξ, 0 < δ ∧ δ < 1/200 ∧ 0 < ξ ∧ 2*ξ+δ < 1/2 ∧
    Batch.PrefixRowBounds W φ m B γ R T δ ξ

def RowBalanceRuns (B γ κ : ℝ) (hu : d.s.β ≤ 1/100000000) : Prop :=
  ∃ᶠ R in atTop, ∃ᶠ T in atTop,
    ColumnRunsWith φ W d s m B κ hu
      (fun J V r => RowBalanceTests φ W d s m B J V γ R T r.c κ)

variable {φ W d s m}
open Alarm.Selection

theorem ColumnRunsWith.refine_finish {ht : d.s.β ≤ 1/100000000} {f g : ℝ → ℝ → Rules → Prop}
    (h : ColumnRunsWith φ W d s m B κ ht f)
    (hf : ∀ᶠ V in atTop, Gauge.BoardTests W φ m B V κ →
      ∀ J r, f J V r → g J V r) :
    ColumnRunsWith φ W d s m B κ ht g := by
  refine (h.and_eventually hf).mono ?_
  rintro V ⟨⟨hv,hJ⟩,hp⟩
  refine ⟨hv,hJ.mono ?_⟩
  intro J hj K₀ δ₀ hδ
  obtain ⟨C,K,δ,c,hK,hd,hc,hC,hC',hK',hd',hd₀,hr,hr',hm,htest⟩ := hj K₀ δ₀ hδ
  exact ⟨C,K,δ,c,hK,hd,hc,hC,hC',hK',hd',hd₀,hr,hr',hm,hp hv _ _ htest⟩

theorem RowBalanceRuns.span {H : ℝ} {ht : d.s.β ≤ 1/100000000}
    (hs : RowBalanceRuns φ W d s m B γ κ ht) (hc : Calibrated φ W d s m B H)
    (hB : 0 < B) (hT : TalentiSharpSobolev4)
    (h₁ : Alarm.OffBall.Clipping W φ 64 B)
    (h₃ : SeedRange φ (Seed.copy W 0) (d.s.β/2) 2 B)
    (hclip : Alarm.OffBall.Clipping W φ (Gauge.crudePrice m.half+2) (B/2))
    (hp : Screens W φ m.half 2 B (Gauge.crudePrice m.half + 13))
    (hγ : d.s.β ≤ γ) (hu : γ ≤ 1) :
    SpanRuns φ W d s m B γ κ ht := by
  obtain ⟨g⟩ := hc.family
  have hh : 103 < m.H := by rw [hc.score]; norm_num
  have hg' := gate_gauges m.half (show d.s.β/2 ≤ 10*s.half.δ by
    exact (half_le_self s.beta.le).trans hc.step) h₃
  have hcores := Gauge.half_cores g hh hB hc.gap.le ht hT hp
  refine (hs.and_eventually (eventually_gt_atTop (0:ℝ))).mono ?_
  rintro R ⟨hR,hposR⟩
  refine (hR.and_eventually (eventually_gt_atTop (0:ℝ))).mono ?_
  rintro T ⟨hr,hposT⟩
  apply hr.refine_finish
  filter_upwards [eventually_ge_atTop (2*R)] with V hVR hV J r htest
  have hEdge := Gauge.edge_ranges W φ m.half hB g.half h₁ hT hh
    (by change s.δ ≤ 4*(d.s.β/2); linarith only [hc.gap,s.beta]) (by linarith only [ht]) hg' V
  have hmass := hV.mass_windows ht hclip hcores hEdge hposR hVR hposT
  obtain ⟨hm,δ,ξ,hδ,hδ',hξ,hξ',hg⟩ := htest
  exact ⟨hm,δ,ξ,hδ,hδ',hξ,hξ',hg.span hδ' hclip hcores hγ hu hmass hposT⟩

end Critical.Trajectory.Chart
