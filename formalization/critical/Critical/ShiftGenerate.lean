import Critical.EdgeRuns

/-! The local velocity existence needed to select the batch
follows from the sampled initial, block and final readings. -/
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



variable {φ W u d s m} {r : Contact.Rates} {J R C θ : ℝ} {a : Rules}

theorem generate_shots (hu : d.s.β ≤ 1/100000000) (hj : 0 < J)
    (hg : ∀ᶠ N in atTop, Nonempty (Gauge W φ m B N))
    (hclip : Alarm.OffBall.Clipping W φ (Gauge.crudePrice m + 2) (B/2))
    (hC : ∀ᶠ N in atTop, Gauge.Covered W φ m B J R N)
    (ha : 1 ≤ C) (hK : 184*(1+C)*64 ≤ a.K) (hd : a.δ ≤ 1/400) (hc : a.c ≤ d.s.β/60)
    (ht : 0 < θ) (hθ : θ ≤ 1/5000)
    (h₀ : ∀ J : ℝ, ∀ᶠ N in atTop, Tangent.Origin.Window φ J C N)
    (hb : ∀ᶠ N in atTop, SampledTests W φ m B J R N C θ a hu) :
    ∀ᶠ k in atTop, Nonempty (Batch W φ m B (observe W φ m B J R a) k) := by
  have hc' := zero_le_one.trans ha
  have hm : ∀ᶠ N in atTop, MeasuredTests W φ m B J R N C θ a hu := by
    filter_upwards [hb,h₀ J,Gauge.base_window φ d.s.β J,
      Gauge.mode_window φ hc'] with N hn hl hx hy
    exact (hn.expanded hl hx hy).measured hl
  have h₁ := ShootingTests.centers hc' hu ht hθ hC (hm.mono fun _ h => h.shooting ha)
  apply Batch.generate _ _ hg
  filter_upwards [h₁,hC,NearSite.rooms W φ m B J hg hj,eventually_gt_atTop (0:ℝ),
    focused_local W φ m J R hu hclip hc'] with N hN hV hr hn hf
  exact (hf a hd hK (by linarith only [hc,hu]) (hN.focused hV hn hr)).1

end Critical.Trajectory.Chart
