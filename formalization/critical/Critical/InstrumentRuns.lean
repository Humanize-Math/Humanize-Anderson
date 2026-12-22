import Critical.ClockTimeTests
import Critical.TensorRuns

/-! Local regularity of eleven observables and the comparison
at one fixed set of physical parameters suffice on every strip. -/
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


def InstrumentRuns (B : ℝ) (r : Contact.Rates) (hu : d.s.β ≤ 1/100000000) : Prop :=
  ∃ᶠ R in atTop, ∀ b : MassBox φ, b.clip = B → b.B = R → 1 ≤ b.M →
    (∀ i, b.time i = Seed.micro (2+1) B i) →
    ∃ᶠ J in atTop, Gauge.TensorControl W φ m B J r ∧
      ∀ f, MeasuredFamily W φ m u B J (r.height φ d.s.β J) b f →
      ∀ K₀ : ℝ, ∀ δ₀ > (0:ℝ), ∃ (a : Rules) (C : ℝ), K₀ ≤ C ∧
        184*(1+C)*64 ≤ a.K ∧ K₀ ≤ a.K ∧ a.δ ≤ 1/400 ∧ a.δ ≤ δ₀ ∧ a.c ≤ d.s.β/60 ∧
        (∃ θ > 0, θ ≤ 1/5000 ∧ ∀ᶠ N in atTop, PointSampledTests W φ m B J b.B N C θ a hu) ∧
        let v := observe W φ m B J b.B a
        (∀ᶠ N in atTop, InstrumentTests W φ m B J b.B N v) ∧
        ∃ᶠ k in atTop, ∀ w : Batch W φ m B v k,
          let p := w.canonical
          let A := r.height φ d.s.β J
          p.Reached u J A f → (∀ v, p.Mounted v u J A f) →
          p.SignalTests u J A f →
          ∃ z : Batch.Transit, 8*v.accumulated ≤ z.D ∧ p.TimeTests f A z r u J

variable {φ W u d s m} {r : Contact.Rates}

theorem InstrumentRuns.tensor {hu : d.s.β ≤ 1/100000000}
    (h : InstrumentRuns φ W u d s m B r hu) (hb : 0 < B)
    (hg : ∀ᶠ N in atTop, Nonempty (Gauge W φ m B N)) :
    TensorRuns φ W u d s m B r hu := by
  refine h.mono ?_
  intro R hR b h₁ h₂ h₃ h₄
  refine ((hR b h₁ h₂ h₃ h₄).and_eventually
    ((eventually_gt_atTop (0:ℝ)).and (eventually_gt_atTop (massPrice φ B b.B)))).mono ?_
  rintro J ⟨⟨hc,hJ⟩,hj,hp⟩
  refine ⟨hc,?_⟩
  intro f hf K₀ δ hδ
  obtain ⟨a,C,hC,hK,hk,hd,hd',hr,hp',hm,hw⟩ := hJ f hf K₀ δ hδ
  refine ⟨a,C,hC,hK,hk,hd,hd',hr,hp',?_,hw⟩
  filter_upwards [hm,tube_eventually hg hj b.pos.1 hp] with N hN hv
  exact hN.faces hv hb hu

end Critical.Trajectory.Chart
