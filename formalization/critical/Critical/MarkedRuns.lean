import Critical.HarmonicRuns
import Critical.TransitSparseMarkedApply
import Critical.TransitSparseTriple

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

def MarkedRuns (B κ : ℝ) (hu : d.s.β ≤ 1/100000000) : Prop :=
  ∃ᶠ R in atTop, Gauge.BoardTests W φ m B R κ ∧ ∃ᶠ J in atTop,
    ∀ K₀ : ℝ, ∀ δ₀ > (0:ℝ), ∃ (C K δ c : ℝ) (hk : 1280 ≤ K) (hd : 0 < δ) (hc : 0 < c),
      let a := Gauge.wideInstrument W φ m B J R hk hd hc C α
      K₀ ≤ C ∧
      184*(1+C)*64 ≤ a.K ∧ K₀ ≤ a.K ∧ a.δ ≤ 1/400 ∧ a.δ ≤ δ₀ ∧ a.c ≤ d.s.β/240 ∧ a.c ≤ δ₀ ∧
      (∃ θ > 0, θ ≤ 1/400000 ∧ ∃ M > 0, ∀ᶠ N in atTop,
        OuterMarkedTests W φ m B J R N C θ M hu) ∧
      Batch.StripControl W φ m e B J R (observe W φ m B J R a) κ

variable {φ W d s m e}


theorem MarkedRuns.harmonic {hu : d.s.β ≤ 1/100000000}
    (h : MarkedRuns φ W d s m e B κ hu)
    (hclip : Alarm.OffBall.Clipping W φ (Gauge.crudePrice m + 2) (B/2))
    (hmv : Alarm.MovingProbes m)
    (hcov : ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ N in atTop, Gauge.Covered W φ m B J R N)
    (htrip : ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ A in atTop, Gauge.Board.Triple W φ m B J R A) :
    HarmonicRuns φ W d s m e B κ hu := by
  refine (h.and_eventually (hcov.and htrip)).mono ?_
  rintro R ⟨⟨h₁,h₂⟩,hr,ht⟩
  refine ⟨h₁,(h₂.and_eventually ((eventually_gt_atTop (0:ℝ)).and (hr.and ht))).mono ?_⟩
  rintro J ⟨hJ,hj,hv,ht'⟩ K₀ δ₀ hδ
  obtain ⟨C,K,δ,c,hk,hd,hc,hC,hK,hk',hd',hd₀,hr,hr',⟨θ,ht,hθ,M,hM,hb⟩,hs⟩ :=
    hJ (max K₀ Tangent.Reading.charge) δ₀ hδ
  refine ⟨C,K,δ,c,hk,hd,hc,(le_max_left _ _).trans hC,hK,(le_max_left _ _).trans hk',
    hd',hd₀,hr,hr',⟨θ,ht,hθ,M,hM,?_⟩,hs⟩
  filter_upwards [hb,hv,marked_to_cells W φ m J R hu hj hclip hmv ht'] with N hb' hv' hf
  exact hf hθ ((le_max_right _ _).trans hC) hv' hb'

end Critical.Trajectory.Chart
