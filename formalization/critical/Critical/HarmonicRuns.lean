import Critical.AnnularRuns
import Critical.TransitArcStripTests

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

def HarmonicRuns (B κ : ℝ) (hu : d.s.β ≤ 1/100000000) : Prop :=
  ∃ᶠ R in atTop, Gauge.BoardTests W φ m B R κ ∧ ∃ᶠ J in atTop,
    ∀ K₀ : ℝ, ∀ δ₀ > (0:ℝ), ∃ (C K δ c : ℝ) (hk : 1280 ≤ K) (hd : 0 < δ) (hc : 0 < c),
      let a := Gauge.wideInstrument W φ m B J R hk hd hc C α
      K₀ ≤ C ∧
      184*(1+C)*64 ≤ a.K ∧ K₀ ≤ a.K ∧ a.δ ≤ 1/400 ∧ a.δ ≤ δ₀ ∧ a.c ≤ d.s.β/240 ∧ a.c ≤ δ₀ ∧
      (∃ θ > 0, θ ≤ 1/400000 ∧ ∃ M > 0, ∀ᶠ N in atTop,
        OuterCellTests W φ m B J R N C θ M hu) ∧
      Batch.StripControl W φ m e B J R (observe W φ m B J R a) κ

variable {φ W d s m e}


theorem HarmonicRuns.annular {hu : d.s.β ≤ 1/100000000}
    (h : HarmonicRuns φ W d s m e B κ hu)
    (hg : ∀ᶠ A in atTop, Nonempty (Gauge W φ m.half B A))
    (hb : 2*d.s.β ≤ γ) (hγ : γ ≤ 1/4) (hκ : 0 < κ) :
    AnnularRuns φ W d s m e B κ hu := by
  refine h.mono ?_
  rintro R ⟨h₁,h₂⟩
  refine ⟨h₁,(h₂.and_eventually (eventually_gt_atTop (0:ℝ))).mono ?_⟩
  rintro J ⟨hJ,hj⟩ K₀ δ₀ hδ
  obtain ⟨C,K,δ,c,hk,hd,hc,hC,hK,hk',hd',hd₀,hr,hr',hm,hs⟩ := hJ K₀ δ₀ hδ
  exact ⟨C,K,δ,c,hk,hd,hc,hC,hK,hk',hd',hd₀,hr,hr',hm,hs.sensor hg hj hb hγ hκ⟩

end Critical.Trajectory.Chart
