import Critical.ShiftRuns
import Critical.ClockLinearTests

/-! Selection from the generator estimates and the actual initial,
iteration and terminal bounds. The choice of sampling estimates
can be made before the cutoff batch is constructed. -/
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

theorem generator_signals (b : MassBox φ) (h₀ : 40 ≤ b.B)
    (hu : d.s.β ≤ 1/100000000) (hb : 0 < B) (g : Alarm.Family m)
    (he : Method.PeelControl W φ s m 2 B J r e)
    (hg : ∀ᶠ N in atTop, Nonempty (Gauge W φ m B N))
    (hs : Spatial.ScarceAt W φ m 2 B J (r.height φ d.s.β J))
    (hv : ∀ a : Rules, ∀ᶠ N in atTop, Gain W φ m B J b.B (r.height φ d.s.β J) N a)
    (hj : b.M < J) (hp : massPrice φ B b.B < J) (hj' : 0 ≤ J)
    (ha : 4*(2*b.B) ≤ r.height φ d.s.β J) :
    ∃ K₀ : ℝ, ∀ a : Rules, K₀ ≤ a.K → a.δ ≤ 1/400 → a.c ≤ d.s.β/60 →
      let v := observe W φ m B J b.B a
      (∀ᶠ N in atTop, GeneratorTests W φ m B J b.B N v r) →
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
    hm
  have ht := trimmed_tests W φ m g hb hj' he v hk₀ hd' (hv v) ho
    (integrated_tests W φ m g hb he v (hv v) hn)
  have ht' := frozen_tests W φ m B hj' v hk₀ hd' (hv v)
    (projected_tests W φ m g hb hj' he v hk₀ hd' (hv v) ht)
  have h₃ := h₂ v hk₂ hd' hc (hv v) (observe_means W φ m B J b.B a) (h₁ v hk₁ hd' ht')
  exact h₃.mono fun _ h w => h w.canonical

variable {R C θ : ℝ} {a : Rules}

theorem generate_expanded (hu : d.s.β ≤ 1/100000000) (hj : 0 < J)
    (hg : ∀ᶠ N in atTop, Nonempty (Gauge W φ m B N))
    (hclip : Alarm.OffBall.Clipping W φ (Gauge.crudePrice m + 2) (B/2))
    (hC : ∀ᶠ N in atTop, Gauge.Covered W φ m B J R N)
    (ha : 1 ≤ C) (hK : 184*(1+C)*64 ≤ a.K) (hd : a.δ ≤ 1/400) (hc : a.c ≤ d.s.β/60)
    (ht : 0 < θ) (hθ : θ ≤ 1/5000)
    (h₀ : ∀ J : ℝ, ∀ᶠ N in atTop, Tangent.Origin.Window φ J C N)
    (hb : ∀ᶠ N in atTop, ExpandedTests W φ m B J R N C θ a hu) :
    ∀ᶠ k in atTop, Nonempty (Batch W φ m B (observe W φ m B J R a) k) := by
  have hc' := zero_le_one.trans ha
  have hm : ∀ᶠ N in atTop, MeasuredTests W φ m B J R N C θ a hu := by
    filter_upwards [hb,h₀ J] with N hn hl
    exact hn.measured hl
  have h₁ := ShootingTests.centers hc' hu ht hθ hC (hm.mono fun _ h => h.shooting ha)
  apply Batch.generate _ _ hg
  filter_upwards [h₁,hC,NearSite.rooms W φ m B J hg hj,eventually_gt_atTop (0:ℝ),
    focused_local W φ m J R hu hclip hc'] with N hN hV hr hn hf
  exact (hf a hd hK (by linarith only [hc,hu]) (hN.focused hV hn hr)).1

end Critical.Trajectory.Chart
