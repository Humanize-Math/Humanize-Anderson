import Critical.ClockWickPinnedTests
import Critical.TransitEdgeTests
import Critical.TransitRuns

/-! The signal estimates are available for all canonical descents.
The observation sensors already measure the fixed-reference mean
before a particular descent is chosen. -/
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



variable {φ W u d s m} {r : Contact.Rates} {J : ℝ} {e : Method.TailRange}

theorem edge_signals (b : MassBox φ) (h₀ : 40 ≤ b.B)
    (hu : d.s.β ≤ 1/100000000) (hb : 0 < B) (g : Alarm.Family m)
    (he : Method.PeelControl W φ s m 2 B J r e)
    (hg : ∀ᶠ N in atTop, Nonempty (Gauge W φ m B N))
    (hs : Spatial.ScarceAt W φ m 2 B J (r.height φ d.s.β J))
    (hv : ∀ a : Rules, ∀ᶠ N in atTop, Gain W φ m B J b.B (r.height φ d.s.β J) N a)
    (hj : b.M < J) (hp : massPrice φ B b.B < J) (hj' : 0 ≤ J)
    (ha : 4*(2*b.B) ≤ r.height φ d.s.β J) :
    ∃ K₀ : ℝ, ∀ a : Rules, K₀ ≤ a.K → a.δ ≤ 1/400 → a.c ≤ d.s.β/60 →
      let v := observe W φ m B J b.B a
      (∀ᶠ N in atTop, PinnedTests W φ m B J b.B N v r) →
      ∀ᶠ k in atTop, ∀ w : Batch W φ m B v k, ∀ u A (f : ∀ i, Option (Launch W i b)),
        w.canonical.SignalTests u J A f := by
  have hβ : d.s.β ≤ 1 := by linarith only [hu]
  have hshort : 2*d.s.β ≤ 1 := by linarith only [hu]
  obtain ⟨K₁,h₁⟩ := operator_tests W φ m B J b.B hβ
  obtain ⟨K₂,h₂⟩ := Batch.direct (rates := r) b hshort h₀ hg hj hp (by linarith only [ha,h₀]) hs.scarce
  refine ⟨max K₁ K₂,?_⟩
  intro a hk hd hc v hm
  obtain ⟨hk₁,hk₂⟩ := max_le_iff.mp hk
  have hd' : a.δ ≤ 1/100 := by linarith only [hd]
  have hk₀ : 1 ≤ a.K := by linarith only [a.size]
  have ho := Gauge.Projected.residual_window W φ m g.profiles B J hj'
  have hn := GeneratorTests.integrated W φ m g hb he v (hv v)
    (PinnedTests.generator W φ m g hb he v (hv v) hm)
  have ht := trimmed_tests W φ m g hb hj' he v hk₀ hd' (hv v) ho
    (integrated_tests W φ m g hb he v (hv v) hn)
  have ht' := frozen_tests W φ m B hj' v hk₀ hd' (hv v)
    (projected_tests W φ m g hb hj' he v hk₀ hd' (hv v) ht)
  have h₃ := h₂ v hk₂ hd' hc (hv v) (observe_means W φ m B J b.B a) (h₁ v hk₁ hd' ht')
  exact h₃.mono fun _ h w => h w.canonical

end Critical.Trajectory.Chart
