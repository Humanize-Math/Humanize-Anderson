import Critical.TransitMomentNeighborhood
import Critical.TransitMomentReadable
import Critical.TransitArcChoice
import Critical.TransitWideProof


/-! The two local estimates are chosen before the cutoff path, the displacement window and the shooting interval. -/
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

def FlightRuns (B : ℝ) (hu : d.s.β ≤ 1/100000000) : Prop :=
  ∃ᶠ R in atTop, ∃ᶠ J in atTop, ∀ b : ℕ → ℕ, (∀ i, 0 < b i) →
    ∀ K₀ : ℝ, ∀ δ₀ > (0:ℝ), ∃ (C K δ c : ℝ) (hk : 1280 ≤ K) (hd : 0 < δ) (hc : 0 < c),
      let a := Gauge.wideInstrument W φ m B J R hk hd hc C α
      K₀ ≤ C ∧
      184*(1+C)*64 ≤ a.K ∧ K₀ ≤ a.K ∧ a.δ ≤ 1/400 ∧ a.δ ≤ δ₀ ∧ a.c ≤ d.s.β/240 ∧ a.c ≤ δ₀ ∧
      (∃ f : ℕ, 2 ≤ f ∧ ∃ θ > 0, θ ≤ 1/5000 ∧ ∃ M > 0, ∀ᶠ N in atTop,
        FlightTests W φ m B J R N C θ M hu f b) ∧
      Batch.StripTests W φ m B J R (observe W φ m B J R a)

end Critical.Trajectory.Chart
