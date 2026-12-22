import Critical.TransitGuidedTests
import Critical.InstrumentRuns

/-! The additional measurement at half speed recovers both opening
bounds by continuation from the first accepted endpoint. -/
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


def GuidedRuns (B : ℝ) (r : Contact.Rates) (hu : d.s.β ≤ 1/100000000) : Prop :=
  ∃ᶠ R in atTop, ∀ b : MassBox φ, b.clip = B → b.B = R → 1 ≤ b.M →
    (∀ i, b.time i = Seed.micro (2+1) B i) →
    ∃ᶠ J in atTop, Gauge.TensorControl W φ m B J r ∧
      ∀ f, MeasuredFamily W φ m u B J (r.height φ d.s.β J) b f →
      ∀ K₀ : ℝ, ∀ δ₀ > (0:ℝ), ∃ (a₀ : Rules) (C : ℝ),
        let a := observe W φ m.half B J b.B a₀
        K₀ ≤ C ∧
        184*(1+C)*64 ≤ a.K ∧ K₀ ≤ a.K ∧ a.δ ≤ 1/400 ∧ a.δ ≤ δ₀ ∧ a.c ≤ d.s.β/60 ∧
        (∃ θ > 0, θ ≤ 1/5000 ∧ ∀ᶠ N in atTop, PointSampledTests W φ m B J b.B N C θ a hu) ∧
        let v := observe W φ m B J b.B a
        (∀ᶠ N in atTop, InstrumentTests W φ m B J b.B N v) ∧
        ∃ᶠ k in atTop, ∀ w : Batch W φ m B v k,
          let p := w.canonical
          let A := r.height φ d.s.β J
          p.Reached u J A f → (∀ v, p.Mounted v u J A f) →
          p.SignalTests u J A f →
          ∃ z : Batch.Transit, 8*v.accumulated ≤ z.D ∧ p.GuidedTests f A z r u J

variable {φ W u d s m} {r : Contact.Rates}

variable [StandardBorelSpace Ω] [Nonempty Ω]

theorem GuidedRuns.instrument {hu : d.s.β ≤ 1/100000000}
    (h : GuidedRuns φ W u d s m B r hu) (hb : 0 < B) (g : Alarm.Family m)
    (hpeel : ∀ J : ℝ, ∃ e : Method.TailRange, Method.PeelControl W φ s m 2 B J r e ∧
      ∀ K : ℝ, 1 < (d.s.β/6)^(1/4:ℝ)*K → Method.PrefixMode W φ s m 2 B J K r)
    (hhalf : ∀ J : ℝ, ∃ e : Method.TailRange, Method.PeelControl W φ s.half m.half 2 B J r e)
    (hs : SeedRange φ (Seed.copy W 0) d.s.β 2 B)
    (hs' : SeedRange φ (Seed.copy W 0) (d.s.β/2) 2 B)
    (hd₀ : d.s.β ≤ 10*s.δ) (hd₁ : s.δ ≤ d.s.β) (hh : 103 < m.H)
    (hT : TalentiSharpSobolev4) (norms : Collar.normalized m)
    (hc : Alarm.OffBall.Clipping W φ 64 B)
    (hc' : Alarm.OffBall.Clipping W φ (|m.badRate|+12) B)
    (hv : ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ a : Rules, ∀ᶠ N in atTop,
      Gain W φ m B J R (r.height φ d.s.β J) N a) :
    InstrumentRuns φ W u d s m B r hu := by
  obtain ⟨K,hK,hm,hk⟩ := alarm_budget s.beta hu
  have hk' : 8*(10*s.setup.δ)*K < 1/100 := by
    have hu' : s.setup.δ ≤ d.s.β := hd₁
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith only [hu'])
      (zero_le_one.trans hK)) hk
  have hu' : 2*d.s.β ≤ 1 := by linarith only [hu]
  have hw := Gauge.uniform W φ m g hh hb hd₁ hu hT
  have hwindows := gate_windows g hh hb hd₀ hd₁ hu hT hc hs'
  refine (h.and_eventually (hwindows.and (hv.and (hw.and ((eventually_ge_atTop (40:ℝ)).and
    (eventually_gt_atTop (100*(radialPrice m P r+1)))))))).mono ?_
  rintro R ⟨hR,hwindows,hv,hw,h₄₀,hprice⟩ b hb₁ hb₂ hb₃ hb₄
  rw [← hb₂] at hwindows hv hw h₄₀ hprice
  refine ((hR b hb₁ hb₂ hb₃ hb₄).and_eventually (hwindows.and (hv.and (hw.and
    ((eventually_gt_atTop b.M).and ((eventually_gt_atTop (massPrice φ B b.B)).and
    ((large_height φ r s.beta (2*b.B)).and (large_height φ r s.half.beta (2*b.B))))))))).mono ?_
  rintro J ⟨⟨htensor,hJ⟩,hgate,hg,hworks,hM,hprice',ha,hA⟩
  refine ⟨htensor,?_⟩
  intro f hf K₀ δ₀ hδ
  obtain ⟨e',he'⟩ := hhalf J
  have hp := Method.Half.range he' hs' hd₀ hA
  have data : Method.Tilt.Data W φ m 2 B J (4*(2*b.B)) r e' (|m.badRate|+12) :=
    ⟨hd₀,hs',hA,he',hp.bounds (by norm_num) hb g (by positivity) hc' hT hh hK hk' hm⟩
  obtain ⟨e,he,hmean⟩ := hpeel J
  obtain ⟨T,hT'⟩ := eventually_atTop.mp
    (radial_bound (by norm_num) hb g hh hK hk' hT he (hmean K hm))
  obtain ⟨a₀,C,hC,hK',hk,hd,hd',hr,hp,hm',htest⟩ := hJ f hf K₀ δ₀ hδ
  let a := observe W φ m.half B J b.B a₀
  let v := observe W φ m B J b.B a
  refine ⟨a,C,hC,hK',hk,hd,hd',hr,hp,hm',?_⟩
  have hrays : ∀ᶠ N in atTop, GateRays W φ m B J b.B N v :=
    (gate_rays W φ m B J b.B).mono fun _ h => h a₀
  refine (htest.and_eventually (scale_tendsto.eventually
    ((eventually_ge_atTop (30/d.s.β)).and (eventually_ge_atTop T)))).mono ?_
  rintro k ⟨hk,hk',ht'⟩ w p A hreach hmount hsignals
  obtain ⟨z,hz,hgiven⟩ := hk w hreach hmount hsignals
  have hctl : Method.Vary.Control W φ m 2 B J b.B A k :=
    fun a ha' hrec => hT' _ (ht'.trans ha') a rfl hrec _ hprice
  have hhist := (hreach.continues (p.stamped f A z J)).shooting hf
    (by linarith only [ha,h₄₀]) hu' hk' hctl
  have hv : v.δ < 1/4 := lt_of_le_of_lt hd (by norm_num)
  exact ⟨z,hz,hgiven.time hv hu' hd₀ hb norms hs hM hprice' (hg v)
    (hworks.mono fun _ hw s => (hw s).1) hgate hrays data ha hctl hf hsignals hhist⟩

end Critical.Trajectory.Chart
