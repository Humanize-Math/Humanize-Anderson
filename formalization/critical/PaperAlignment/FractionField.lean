import PaperAlignment.FractionDirection
import PaperAlignment.FractionCompact

/-! Compact sets can be chosen after fixing the strip. Each trajectory
has one common smooth field for its whole finite family of tests. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance fractionFieldFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1550000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

open Method.MeanPath Method.Vary

open Alarm.Selection

variable [StandardBorelSpace Ω] [Nonempty Ω]



theorem paper_fraction_field :
    ∀ᶠ β in 𝓝[>] (0:ℝ), ∀ᶠ B in atTop, ∃ (q : Seed.Plan β) (m : Method q.setup),
      ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ C in atTop,
      ∀ θ : ℝ, 0 < θ → θ ≤ 1/5000000000 →
      ∀ᶠ M in atTop, ∀ E : ℝ, ∀ᶠ N in atTop,
        Gauge.Board.TensorPoint W φ m B J R N C θ M E ∧
        ∀ (s : Gauge W φ m B N) (D : Set StripPoint), IsCompact D →
        (∀ p ∈ D, s.CompactDomain J R p) →
        ∀ (ι : Type) [Finite ι] (k : ι → ℝ) (f : ι → UnitTorusL2),
        (∀ i, k i ∈ Set.Icc 1 (4*N)) → (∀ i, ‖f i‖ ≤ E) →
          FieldSpeed.CompactField (Gauge.detectors W φ m B N k f) D N C θ
            (Real.exp (-N/100)) := by
  filter_upwards [paper_fraction_trial φ W] with β hh
  filter_upwards [hh] with B he
  obtain ⟨q,m,hb,_,_,_,_,_,_,_,h⟩ := he
  have hb' : β ≤ 1 := by linarith only [hb]
  refine ⟨q,m,?_⟩
  filter_upwards [h.damped hb] with R hR
  filter_upwards [hR] with J hJ
  filter_upwards [hJ,eventually_ge_atTop (0:ℝ)] with C hC hc
  intro θ ht hu
  filter_upwards [hC θ ht hu] with M hM
  intro E
  filter_upwards [hM E,eventually_ge_atTop (64:ℝ)] with N hN hn
  have hn' : 0 < N := by linarith only [hn]
  refine ⟨hN,?_⟩
  intro s D hD hp ι _ k f hk hf
  exact FieldSpeed.compact_field hn' hc (Real.exp_pos _) hD (fun p hx => (hp p hx).1)
    (fun p hx => (hp p hx).drift hb' hn)
    (fun p hx => hN.direction_at (hp p hx) hb' hn' k f hk hf)

#print axioms paper_fraction_field
end Critical.Trajectory.Chart
