import PaperAlignment.FractionFull
import PaperAlignment.FractionPoint

/-! The scalar part of T:decay and T:testdir. The method is selected
before the mass and cap constants. Closed endpoint conditions suffice.
The choice of the direction is simultaneous for the whole bounded set. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance fractionEndFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1550000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

open Method.MeanPath Method.Vary

open Alarm.Selection

variable [StandardBorelSpace Ω] [Nonempty Ω]


theorem paper_scalar_fixed_fraction (hφ : Amplitude.SymmetricKernel φ) :
    ∀ᶠ β in 𝓝[>] (0:ℝ), ∀ᶠ B in atTop, ∃ (q : Seed.Plan β) (m : Method q.setup),
      β ≤ 1/100000000 ∧ β ≤ 10*q.δ ∧ q.δ ≤ β ∧ Nonempty (Alarm.Family m) ∧
      103 < m.H ∧ m.ReadyBasis φ (2+1) B ∧
      ∀ H A₁ : ℝ, 0 < H → 0 < A₁ → ∀ᶠ C in atTop,
      ∀ θ : ℝ, 0 < θ → θ ≤ 1/5000000000 →
      ∀ᶠ M in atTop, ∀ E : ℝ, ∀ᶠ n : ℕ in atTop,
        Nonempty (Gauge W φ m B n) ∧ ∀ (s : Gauge W φ m B n) (L c Q d : ℝ),
        Amplitude.Working β H n L c Q d → s.ScalarCap A₁ L c Q d →
        ∀ a₀ : Body, IntegerDirection s L c Q d C θ M E a₀ := by
  filter_upwards [paper_fraction_trial φ W] with β hh
  filter_upwards [hh] with B he
  obtain ⟨q,m,hb,h₁,h₂,hg,h₃,h₄,hm,hd,h⟩ := he
  exact ⟨q,m,hb,h₁,h₂,hg,h₃,h₄,fun _ _ hH hA => h.scalar hb hφ hm (hd hφ) hH hA⟩

#print axioms paper_scalar_fixed_fraction

end Critical.Trajectory.Chart
