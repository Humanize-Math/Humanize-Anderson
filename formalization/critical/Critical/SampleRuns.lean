import Critical.FilteredRuns
import Critical.TransitArcSampleTests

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

def SampleRuns (B κ : ℝ) (hu : d.s.β ≤ 1/100000000) : Prop :=
  ∃ᶠ R in atTop, Gauge.BoardTests W φ m B R κ ∧ ∃ᶠ J in atTop,
    ∀ K₀ : ℝ, ∀ δ₀ > (0:ℝ), ∃ (C K δ c : ℝ) (hk : 1280 ≤ K) (hd : 0 < δ) (hc : 0 < c),
      let a := Gauge.wideInstrument W φ m B J R hk hd hc C α
      K₀ ≤ C ∧
      184*(1+C)*64 ≤ a.K ∧ K₀ ≤ a.K ∧ a.δ ≤ 1/400 ∧ a.δ ≤ δ₀ ∧ a.c ≤ d.s.β/240 ∧ a.c ≤ δ₀ ∧
      (∃ θ > 0, θ ≤ 1/400000 ∧ ∃ M > 0, ∀ᶠ N in atTop,
        OuterFilteredTests W φ m B J R N C θ M hu) ∧
      Batch.SampleTests W φ m e B J R c κ



open Alarm.Selection

def SampleEstimates {α b β γ : ℝ} (p : Parameters α b β) (e : Parameters α b γ)
    (κ : ℝ) : Prop :=
  ∀ᶠ B in atTop, Seed.OffNodes γ γ B →
    ∃ l : Alarm.Direct.List, ∃ᶠ n in atTop, ∃ l' : Alarm.Direct.List, ∃ n' : ℕ,
      SampleRuns φ W p.readout (p.heatSeed φ W B) (p.heatCandidate φ W B l n)
        (e.heatCandidate φ W B l' n') B κ p.tiny


variable {φ W d s m e}

theorem SampleRuns.filtered {H : ℝ} (hc : Calibrated φ W d s m B H)
    (hB : 0 < B) (hT : TalentiSharpSobolev4) (hβ : 2*d.s.β ≤ 1/100000000)
    (h : Alarm.OffBall.Clipping W φ H B) (h₁ : Alarm.OffBall.Clipping W φ 64 B)
    (h₂ : SeedRange φ (Seed.copy W 0) d.s.β 2 B)
    (h₃ : SeedRange φ (Seed.copy W 0) (d.s.β/2) 2 B)
    (h₄ : SeedRange φ (Seed.copy W 0) (2*d.s.β) 2 B)
    (hclip : Alarm.OffBall.Clipping W φ (Gauge.crudePrice m.half+2) (B/2))
    (hp : Screens W φ m.half 2 B (Gauge.crudePrice m.half + 13))
    (hb : 40*d.s.β ≤ κ) (hk : 0 < κ) (hk' : 400000*κ ≤ γ) (hu : γ ≤ 1/1000)
    (hw : Gauge.SensorWindows W φ e B)
    {ht : d.s.β ≤ 1/100000000} (hs : SampleRuns φ W d s m e B κ ht) :
    FilteredRuns φ W d s m e B κ ht := by
  obtain ⟨g⟩ := hc.family
  have hh : 103 < m.H := by rw [hc.score]; norm_num
  have hg := gate_gauges m hc.step h₂
  have hg' := gate_gauges m.half (show d.s.β/2 ≤ 10*s.half.δ by
    exact (half_le_self s.beta.le).trans hc.step) h₃
  have hv := Gauge.half_cores g hh hB hc.gap.le ht hT hp
  refine (hs.and_eventually (hv.and (eventually_ge_atTop (0:ℝ)))).mono ?_
  rintro V ⟨⟨hV,hJ⟩,hv,hpos⟩
  obtain ⟨U,hm⟩ := (hc.mass_comparisons hB hT hβ h h₁ h₂ h₃ h₄
    hclip hp hb hk hk' hu V).exists
  refine ⟨hV,(hJ.and_eventually (hm.and hv)).mono ?_⟩
  rintro J ⟨hJ,hf,hcore⟩ K₀ δ₀ hδ
  obtain ⟨C,K,δ,c,hK,hd,hc',hC,hC',hK',hd',hd₀,hr,hr',hm',htest⟩ := hJ K₀ δ₀ hδ
  refine ⟨C,K,δ,c,hK,hd,hc',hC,hC',hK',hd',hd₀,hr,hr',hm',
    htest.control (by linarith only [hb,hk,hk']) hk hw hf ?_⟩
  filter_upwards [Batch.visit_rates m hg hg' hpos ht hcore hclip
    (show 4*d.s.β ≤ γ by linarith only [hb,hk,hk']) (by linarith only [hu]) hk
    (by linarith only [hu,hk',hk])] with N hN
  exact hN hK hd hc' C

end Critical.Trajectory.Chart
