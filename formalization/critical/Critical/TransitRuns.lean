import Critical.TransitTests
import Critical.ClockModeTests

/-! A common sequence of analytic estimates. The path uses the
actual mesh, the canonical batch and the physical readings. -/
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


def TransitRuns (B : ℝ) (r : Contact.Rates) (hu : d.s.β ≤ 1/100000000) : Prop :=
  ∃ᶠ R in atTop, ∀ b : MassBox φ, b.clip = B → b.B = R → 1 ≤ b.M →
    (∀ i, b.time i = Seed.micro (2+1) B i) →
    ∃ᶠ J in atTop,
      ∀ f, MeasuredFamily W φ m u B J (r.height φ d.s.β J) b f →
      ∀ K₀ : ℝ, ∃ (a : Rules) (C : ℝ), 1 ≤ C ∧
        184*(1+C)*64 ≤ a.K ∧ K₀ ≤ a.K ∧ a.δ ≤ 1/400 ∧ a.c ≤ d.s.β/60 ∧
        (∃ θ > 0, θ ≤ 1/5000 ∧ ∀ᶠ N in atTop, MeasuredTests W φ m B J b.B N C θ a hu) ∧
        let v := observe W φ m B J b.B a
        (∀ᶠ N in atTop, GeneratorTests W φ m B J b.B N v r) ∧
        ∃ᶠ k in atTop, ∀ w : Batch W φ m B v k,
          let p := w.canonical
          let A := r.height φ d.s.β J
          p.Reached u J A f → (∀ v, p.Mounted v u J A f) →
          ∃ z : Batch.Transit, p.TransitTests f A z r u J

variable {φ W u d s m} {r : Contact.Rates}

theorem TransitRuns.focused {hu : d.s.β ≤ 1/100000000}
    (h : TransitRuns φ W u d s m B r hu) (hb : 0 < B) (g : Alarm.Family m)
    (hh : 103 < m.H) (hδ : s.δ ≤ d.s.β)
    (hT : TalentiSharpSobolev4) (norms : Collar.normalized m)
    (hc : Alarm.OffBall.Clipping W φ 64 B)
    (hc' : Alarm.OffBall.Clipping W φ (|m.badRate|+12) B)
    (hpeel : ∀ J : ℝ, ∃ e : Method.TailRange, Method.PeelControl W φ s m 2 B J r e)
    (hg : ∀ᶠ N in atTop, Nonempty (Gauge W φ m B N))
    (hv : ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ a : Rules, ∀ᶠ N in atTop,
      Gain W φ m B J R (r.height φ d.s.β J) N a)
    (hcover : ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ N in atTop, Gauge.Covered W φ m B J R N) :
    FocusedRuns φ W u d s m B r := by
  refine (h.and_eventually (hv.and hcover)).mono ?_
  rintro R ⟨hR,hv,hcov⟩ b hb₁ hb₂ hb₃ hb₄
  rw [← hb₂] at hv hcov
  refine ((hR b hb₁ hb₂ hb₃ hb₄).and_eventually
    (hv.and (hcov.and (eventually_gt_atTop (0:ℝ))))).mono ?_
  rintro J ⟨hJ,hg',hC,hj⟩ f hf K₀
  obtain ⟨e,he⟩ := hpeel J
  obtain ⟨a,C,ha,hK,hk,hd,hr,⟨θ,ht,hθ,hb'⟩,hm,hw⟩ := hJ f hf K₀
  let v := observe W φ m B J b.B a
  have hd' : a.δ ≤ 1/100 := by linarith only [hd]
  have hk' : 1 ≤ a.K := by linarith only [a.size]
  have ho := Gauge.Projected.residual_window W φ m g.profiles B J hj.le
  have hn := GeneratorTests.integrated W φ m g hb he v (hg' v) hm
  have h₀ := zero_le_one.trans ha
  have h₁ := ShootingTests.centers h₀ hu ht hθ hC (hb'.mono fun _ h => h.shooting ha)
  refine ⟨a,C,h₀,hK,hk,hd,hr,?_,trimmed_tests W φ m g hb hj.le he v hk' hd' (hg' v) ho
    (integrated_tests W φ m g hb he v (hg' v) hn),hw.mono ?_⟩
  · filter_upwards [h₁,hC,NearSite.rooms W φ m B J hg hj,eventually_gt_atTop (0:ℝ)]
      with N hN hV hr hn
    exact hN.focused hV hn hr
  intro k hk w p A hp hmount
  obtain ⟨z,hz⟩ := hk w hp hmount
  exact ⟨p.stamped f A z J,(p.installed f A z J).align φ W d B s m,
    hz.physical hf hmount g hh hb hδ hu hT norms hc hc'⟩

end Critical.Trajectory.Chart
