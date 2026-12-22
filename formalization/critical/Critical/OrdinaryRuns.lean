import Critical.JetRuns
import Critical.OriginReadSample
import Critical.ClockTimeMeter

/-! The kinetic displacement and the centered initial square follow
from the estimates on actual physical fields. -/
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


def OrdinaryRuns (B : ℝ) (r : Contact.Rates) (hu : d.s.β ≤ 1/100000000) : Prop :=
  ∃ᶠ R in atTop, ∀ b : MassBox φ, b.clip = B → b.B = R → 1 ≤ b.M →
    (∀ i, b.time i = Seed.micro (2+1) B i) →
    ∃ᶠ J in atTop, Gauge.BoxControl W φ m B J r ∧
      ∀ f, MeasuredFamily W φ m u B J (r.height φ d.s.β J) b f →
      ∀ K₀ : ℝ, ∀ δ₀ > (0:ℝ), ∃ (a₀ : Rules) (C : ℝ),
        let a := observe W φ m.half B J b.B a₀
        K₀ ≤ C ∧
        184*(1+C)*64 ≤ a.K ∧ K₀ ≤ a.K ∧ a.δ ≤ 1/400 ∧ a.δ ≤ δ₀ ∧ a.c ≤ d.s.β/60 ∧
        (∃ θ > 0, θ ≤ 1/5000 ∧ ∀ᶠ N in atTop, ReadSampledTests W φ m B J b.B N C θ a hu) ∧
        let v := observe W φ m B J b.B a
        (∀ᶠ N in atTop, MeterTests W φ m B J b.B N v) ∧
        ∃ᶠ k in atTop, ∀ w : Batch W φ m B v k,
          let p := w.canonical
          let A := r.height φ d.s.β J
          p.Reached u J A f → (∀ v, p.Mounted v u J A f) →
          p.SignalTests u J A f →
          ∃ z : Batch.Transit, 8*v.accumulated ≤ z.D ∧ p.GuidedTests f A z r u J

variable {φ W u d s m} {r : Contact.Rates}

theorem OrdinaryRuns.jets {hu : d.s.β ≤ 1/100000000}
    (h : OrdinaryRuns φ W u d s m B r hu) (hb : 0 < B) (g : Alarm.Family m)
    (hpeel : ∀ J : ℝ, ∃ e : Method.TailRange, Method.PeelControl W φ s m 2 B J r e)
    (hfield : ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ N in atTop,
      Gauge.JetSafe W φ m B J R N)
    (hv : ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ a : Rules, ∀ᶠ N in atTop,
      Gain W φ m B J R (r.height φ d.s.β J) N a) :
    JetRuns φ W u d s m B r hu := by
  refine (h.and_eventually (hv.and hfield)).mono ?_
  rintro R ⟨hR,hv,hs⟩ b hb₁ hb₂ hb₃ hb₄
  rw [← hb₂] at hv hs
  refine ((hR b hb₁ hb₂ hb₃ hb₄).and_eventually (hv.and hs)).mono ?_
  rintro J ⟨⟨hc,hJ⟩,hg,hf'⟩
  refine ⟨hc,?_⟩
  intro f hf K₀ δ₀ hδ
  obtain ⟨e,he⟩ := hpeel J
  obtain ⟨K₁,hshift⟩ := Gauge.shift_order he hb hu g
  obtain ⟨a₀,C,hC,hK,hk,hd,hd',hr,⟨θ,ht,hθ,hb'⟩,hm,hw⟩ := hJ f hf (max K₀ K₁) δ₀ hδ
  let a := observe W φ m.half B J b.B a₀
  let v := observe W φ m B J b.B a
  refine ⟨a₀,C,(le_max_left _ _).trans hC,hK,(le_max_left _ _).trans hk,hd,hd',hr,
    ⟨θ,ht,hθ,?_⟩,?_,hw⟩
  · filter_upwards [hb',hf',Gauge.read_cost W φ m g.profiles B J hu] with N h₁ h₂ h₃
    exact h₁.jet h₂ h₃
  · filter_upwards [hm,hshift,hg v] with N h₁ h₂ h₃
    exact h₁.instrument (h₂ (a:=v) ((le_max_right _ _).trans hk) h₃)

end Critical.Trajectory.Chart
