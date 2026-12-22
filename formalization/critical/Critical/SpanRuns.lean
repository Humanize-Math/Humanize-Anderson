import Critical.RawRuns
import Critical.TransitArcPrefixSpanBounds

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


def SpanTests (B J V γ R T c κ : ℝ) : Prop :=
  (∀ᶠ N in atTop, Batch.VisitSigned W φ m B J V γ N c κ) ∧
  ∃ δ ξ, 0 < δ ∧ δ < 1/200 ∧ 0 < ξ ∧ 2*ξ+δ < 1/2 ∧
    Batch.PrefixSpanBounds W φ m B γ R T δ ξ

def SpanRuns (B γ κ : ℝ) (hu : d.s.β ≤ 1/100000000) : Prop :=
  ∃ᶠ R in atTop, ∃ᶠ T in atTop,
    ColumnRunsWith φ W d s m B κ hu
      (fun J V r => SpanTests φ W d s m B J V γ R T r.c κ)

variable {φ W d s m}
open Alarm.Selection

theorem ColumnRunsWith.map_finish {ht : d.s.β ≤ 1/100000000} {f g : ℝ → ℝ → Rules → Prop}
    (h : ColumnRunsWith φ W d s m B κ ht f) (hf : ∀ J V r, f J V r → g J V r) :
    ColumnRunsWith φ W d s m B κ ht g := by
  refine h.mono ?_
  rintro V ⟨hv,hJ⟩
  refine ⟨hv,hJ.mono ?_⟩
  intro J hj K₀ δ₀ hδ
  obtain ⟨C,K,δ,c,hK,hd,hc,hC,hC',hK',hd',hd₀,hr,hr',hm,htest⟩ := hj K₀ δ₀ hδ
  exact ⟨C,K,δ,c,hK,hd,hc,hC,hC',hK',hd',hd₀,hr,hr',hm,hf _ _ _ htest⟩

theorem SpanRuns.raw {H : ℝ} {ht : d.s.β ≤ 1/100000000}
    (h : SpanRuns φ W d s m B γ κ ht) (hcal : Calibrated φ W d s m B H)
    (hB : 0 < B) (hT : TalentiSharpSobolev4) (hγ : d.s.β < γ) (hu : γ ≤ 1/1000) :
    RawRuns φ W d s m B γ κ ht := by
  refine h.mono fun R hR => (hR.and_eventually (eventually_gt_atTop (0:ℝ))).mono ?_
  rintro T ⟨h₀,hpos⟩
  apply h₀.map_finish
  rintro J V r ⟨hm,δ,ξ,hδ,hδ',hξ,hξ',hg⟩
  have he := hg.raw hcal.family.some hB hT hξ (by linarith only [hξ',hδ]) hδ' hγ hu hpos
  exact ⟨hm,δ,ξ,hδ,hδ',hξ,hξ',he⟩

end Critical.Trajectory.Chart
