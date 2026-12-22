import PaperAlignment.VaryEndpointUniform
import Critical.ReadRuns
import Critical.ClockLinearTests

/-! Extraction of generators and local bounds from the physical grid for the
moving matrix. These tests are chosen before the shrinking matrix window. -/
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

open MatrixStart
variable {ι : Type*} {l : Filter ι} {x : ι → VaryEndpoint.Frame}

theorem matrix_signals (hw : VaryEndpoint.Window l u (fun n => (x n).i) (fun n => (x n).G)) (b : MassBox φ) (h₀ : 40 ≤ b.B)
    (hu : d.s.β ≤ 1/100000000) (hb : 0 < B) (g : Alarm.Family m)
    (he : Method.PeelControl W φ s m 2 B J r e)
    (hg : ∀ᶠ N in atTop, Nonempty (Gauge W φ m B N))
    (hs : Spatial.ScarceAt W φ m 2 B J (r.height φ d.s.β J))
    (hv : ∀ a : Rules, ∀ᶠ N in atTop, Gain W φ m B J b.B (r.height φ d.s.β J) N a)
    (hj : b.M < J) (hp : massPrice φ B b.B < J) (hj' : 0 ≤ J)
    (ha : 4*(2*b.B) ≤ r.height φ d.s.β J)
    (hin : ∀ᶠ n in l, ∃ t : Sweep W (x n).initial b, t.Measured m B J (r.height φ d.s.β J) ∧
        Shooting.Crossing b.B t.F (b.ends (x n).i))
    (hctrl : ∀ᶠ k in atTop, Method.Vary.Control W φ m 2 B J b.B (r.height φ d.s.β J) k) :
    ∃ K₀ : ℝ, ∀ a : Rules, K₀ ≤ a.K → a.δ ≤ 1/400 → a.c ≤ d.s.β/60 →
      let v := observe W φ m B J b.B a
      (∀ᶠ N in atTop, GeneratorTests W φ m B J b.B N v r) →
      (∀ᶠ N in atTop, v.Local N) →
      ∀ᶠ k in atTop, ∀ᶠ n in l, ∃ p : Walk W m B (x n) b k,
        p.Control J (r.height φ d.s.β J) (|u|+1) v := by
  have hβ : d.s.β ≤ 1 := by linarith only [hu]
  have hshort : 2*d.s.β ≤ 1 := by linarith only [hu]
  obtain ⟨K₁,h₁⟩ := operator_tests W φ m B J b.B hβ
  obtain ⟨K₂,h₂⟩ := MatrixStart.from_grid (rates := r) hw b hshort h₀ hg hj hp (by linarith only [ha,h₀]) hs.scarce hin hctrl
  refine ⟨max K₁ K₂,?_⟩
  intro a hk hd hc v hm hl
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
  exact h₂ v hk₂ hd' hc hl (hv v) (observe_means W φ m B J b.B a) (h₁ v hk₁ hd' ht')

variable {R C θ : ℝ} {a : Rules}

theorem matrix_expanded (hu : d.s.β ≤ 1/100000000) (hj : 0 < J)
    (hg : ∀ᶠ N in atTop, Nonempty (Gauge W φ m B N))
    (hclip : Alarm.OffBall.Clipping W φ (Gauge.crudePrice m + 2) (B/2))
    (hC : ∀ᶠ N in atTop, Gauge.Covered W φ m B J R N)
    (ha : 1 ≤ C) (hK : 184*(1+C)*64 ≤ a.K) (hd : a.δ ≤ 1/400) (hc : a.c ≤ d.s.β/60)
    (ht : 0 < θ) (hθ : θ ≤ 1/5000)
    (h₀ : ∀ J : ℝ, ∀ᶠ N in atTop, Tangent.Origin.Window φ J C N)
    (hb : ∀ᶠ N in atTop, ExpandedTests W φ m B J R N C θ a hu) :
    ∀ᶠ N in atTop, (observe W φ m B J R a).Local N := by
  have hc' := zero_le_one.trans ha
  have hm : ∀ᶠ N in atTop, MeasuredTests W φ m B J R N C θ a hu := by
    filter_upwards [hb,h₀ J] with N hn hl
    exact hn.measured hl
  have h₁ := ShootingTests.centers hc' hu ht hθ hC (hm.mono fun _ h => h.shooting ha)
  filter_upwards [h₁,hC,NearSite.rooms W φ m B J hg hj,eventually_gt_atTop (0:ℝ),
    focused_local W φ m J R hu hclip hc'] with N hN hV hr hn hf
  exact (hf a hd hK (by linarith only [hc,hu]) (hN.focused hV hn hr)).1

end Critical.Trajectory.Chart
