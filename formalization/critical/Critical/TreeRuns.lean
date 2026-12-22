import Critical.TimedRuns
import Critical.OriginPointSample
import Critical.OriginFieldSafe

/-! Initial mass derivatives and the binary part of the spectral
generator are consequences of the field equations. -/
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


def TreeRuns (B : ℝ) (r : Contact.Rates) (hu : d.s.β ≤ 1/100000000) : Prop :=
  ∃ᶠ R in atTop, ∀ b : MassBox φ, b.clip = B → b.B = R → 1 ≤ b.M →
    (∀ i, b.time i = Seed.micro (2+1) B i) →
    ∃ᶠ J in atTop,
      ∀ f, MeasuredFamily W φ m u B J (r.height φ d.s.β J) b f →
      ∀ K₀ : ℝ, ∃ (a : Rules) (C : ℝ), K₀ ≤ C ∧
        184*(1+C)*64 ≤ a.K ∧ K₀ ≤ a.K ∧ a.δ ≤ 1/400 ∧ a.c ≤ d.s.β/60 ∧
        (∃ θ > 0, θ ≤ 1/5000 ∧ ∀ᶠ N in atTop, PointSampledTests W φ m B J b.B N C θ a hu) ∧
        let v := observe W φ m B J b.B a
        (∀ᶠ N in atTop, TreeTests W φ m B J b.B N v r) ∧
        (∀ᶠ N in atTop, TimedTrees W φ m B J b.B N v r) ∧
        ∃ᶠ k in atTop, ∀ w : Batch W φ m B v k,
          let p := w.canonical
          let A := r.height φ d.s.β J
          p.Reached u J A f → (∀ v, p.Mounted v u J A f) →
          p.SignalTests u J A f →
          ∃ z : Batch.Transit, 8*v.accumulated ≤ z.D ∧ p.TimeTests f A z r u J

variable {φ W u d s m} {r : Contact.Rates}

theorem TreeRuns.readings {hu : d.s.β ≤ 1/100000000}
    (h : TreeRuns φ W u d s m B r hu) (hb : 0 < B) (g : Alarm.Family m)
    (hpeel : ∀ J : ℝ, ∃ e : Method.TailRange, Method.PeelControl W φ s m 2 B J r e ∧
      ∀ K : ℝ, 1 < (d.s.β/6)^(1/4:ℝ)*K → Method.PrefixMode W φ s m 2 B J K r)
    (hfield : ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ N in atTop,
      Gauge.FieldSafe W φ m B J R N)
    (hv : ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ a : Rules, ∀ᶠ N in atTop,
      Gain W φ m B J R (r.height φ d.s.β J) N a) :
    TimedRuns φ W u d s m B r hu := by
  obtain ⟨C₀,h₀⟩ := eventually_atTop.mp (Tangent.Origin.window φ)
  refine (h.and_eventually (hv.and hfield)).mono ?_
  rintro R ⟨hR,hv,hs⟩ b hb₁ hb₂ hb₃ hb₄
  rw [← hb₂] at hv hs
  refine ((hR b hb₁ hb₂ hb₃ hb₄).and_eventually (hv.and hs)).mono ?_
  rintro J ⟨hJ,hg,hf'⟩ f hf K₀
  obtain ⟨e,he,_⟩ := hpeel J
  obtain ⟨a,C,hC,hK,hk,hd,hr,⟨θ,ht,hθ,hb'⟩,hm,htime,hw⟩ := hJ f hf (max K₀ (max 1 C₀))
  obtain ⟨ha',ha''⟩ := max_le_iff.mp ((le_max_right _ _).trans hC)
  let v := observe W φ m B J b.B a
  refine ⟨a,C,(le_max_left _ _).trans hC,hK,(le_max_left _ _).trans hk,hd,hr,
    ⟨θ,ht,hθ,?_⟩,TreeTests.generator W φ m g hb he v (hg v) hm,htime,hw⟩
  exact FieldSampledTests.eventually_expanded (PointSampledTests.eventually_sampled hb' hf') (zero_le_one.trans ha') (h₀ C ha'' J) hf'

end Critical.Trajectory.Chart
