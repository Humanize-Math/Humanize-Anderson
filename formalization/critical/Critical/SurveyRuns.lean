import Critical.FlightRuns
import Critical.TransitArcSelection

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

def SensorRuns (B κ : ℝ) (hu : d.s.β ≤ 1/100000000) : Prop :=
  ∃ᶠ R in atTop, Gauge.SurveyTests W φ m B R κ ∧ ∃ᶠ J in atTop, ∀ b : ℕ → ℕ, (∀ i, 0 < b i) →
    ∀ K₀ : ℝ, ∀ δ₀ > (0:ℝ), ∃ (C K δ c : ℝ) (hk : 1280 ≤ K) (hd : 0 < δ) (hc : 0 < c),
      let a := Gauge.wideInstrument W φ m B J R hk hd hc C α
      K₀ ≤ C ∧
      184*(1+C)*64 ≤ a.K ∧ K₀ ≤ a.K ∧ a.δ ≤ 1/400 ∧ a.δ ≤ δ₀ ∧ a.c ≤ d.s.β/240 ∧ a.c ≤ δ₀ ∧
      (∃ f : ℕ, 2 ≤ f ∧ ∃ θ > 0, θ ≤ 1/5000 ∧ ∃ M > 0, ∀ᶠ N in atTop,
        FlightTests W φ m B J R N C θ M hu f b) ∧
      Batch.SensorControl W φ m e B J R (observe W φ m B J R a) κ

variable {φ W d s m e}

theorem SensorRuns.flight {hu : d.s.β ≤ 1/100000000}
    (h : SensorRuns φ W d s m e B κ hu)
    (he : Gauge.FastSource φ W e B) (hγ : d.s.β ≤ γ) (hn : Seed.OffNodes γ q.setup.g B)
    (hk : 0 < κ) (hκ : 8000000*(d.s.β/2) < 3*κ) :
    FlightRuns φ W d s m B hu := by
  apply h.mono
  rintro R ⟨hm,hR⟩
  apply hR.mono
  intro J hJ b hb K₀ δ₀ hδ
  obtain ⟨C,K,δ,c,h₀,h₁,h₂,hC,hK,hK',hd,hd',hc,hc',hf,hs⟩ := hJ b hb K₀ δ₀ hδ
  exact ⟨C,K,δ,c,h₀,h₁,h₂,hC,hK,hK',hd,hd',hc,hc',hf,κ,hk,hκ,.inl (hs.bounds he hγ hn),hm⟩

end Critical.Trajectory.Chart
