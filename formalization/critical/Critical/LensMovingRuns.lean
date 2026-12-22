import Critical.MovingRuns
import Critical.TransitLensClose

/-! The two mean measurements and the controlled damped tests are
taken on the same velocities. The earlier reading supplies every reset,
including the first non-dyadic step. -/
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


def LensMovingRuns (B : ℝ) (r : Contact.Rates) (hu : d.s.β ≤ 1/100000000) : Prop :=
  ∃ᶠ R in atTop, ∀ b : MassBox φ, b.clip = B → b.B = R → 1 ≤ b.M →
    (∀ i, b.time i = Seed.micro (2+1) B i) →
    ∃ᶠ J in atTop, Gauge.BoxControl W φ m B J r ∧
      ∀ f, MeasuredFamily W φ m u B J (r.height φ d.s.β J) b f →
      ∀ K₀ : ℝ, ∀ δ₀ > (0:ℝ), ∃ (a₀ : Rules) (C : ℝ),
        let a := observe W φ m.half B J b.B (observeTests W φ m B J b.B C α a₀)
        K₀ ≤ C ∧
        184*(1+C)*64 ≤ a.K ∧ K₀ ≤ a.K ∧ a.δ ≤ 1/400 ∧ a.δ ≤ δ₀ ∧ a.c ≤ d.s.β/60 ∧
        (∃ θ > 0, θ ≤ 1/5000 ∧ ∀ᶠ N in atTop, JetSampledTests W φ m B J b.B N C θ a hu) ∧
        let v := observe W φ m B J b.B a
        (∀ᶠ N in atTop, MovingChecks W φ m B J b.B N v) ∧
        ∃ᶠ k in atTop, ∀ w : Batch W φ m B v k,
          let p := w.canonical
          let A := r.height φ d.s.β J
          p.Reached u J A f → (∀ v, p.Mounted v u J A f) →
          p.SignalTests u J A f →
          ∃ z : Batch.Transit, 8*v.accumulated ≤ z.D ∧ p.SegmentTests f A z r u J

variable {φ W u d s m} {r : Contact.Rates}

variable [StandardBorelSpace Ω] [Nonempty Ω]

theorem LensMovingRuns.timed {hu : d.s.β ≤ 1/100000000}
    (h : LensMovingRuns φ W u d s m B r hu) (hb : 0 < B) (g : Alarm.Family m)
    (hpeel : ∀ J : ℝ, ∃ e : Method.TailRange, Method.PeelControl W φ s m 2 B J r e ∧
      ∀ K : ℝ, 1 < (d.s.β/6)^(1/4:ℝ)*K → Method.PrefixMode W φ s m 2 B J K r)
    (hhalf : ∀ J : ℝ, ∃ e : Method.TailRange, Method.PeelControl W φ s.half m.half 2 B J r e)
    (hs : SeedRange φ (Seed.copy W 0) d.s.β 2 B)
    (hs' : SeedRange φ (Seed.copy W 0) (d.s.β/2) 2 B)
    (hd₀ : d.s.β ≤ 10*s.δ) (hd₁ : s.δ ≤ d.s.β) (hh : 103 < m.H)
    (hT : TalentiSharpSobolev4) (norms : Collar.normalized m)
    (hc : Alarm.OffBall.Clipping W φ 64 B)
    (hc' : Alarm.OffBall.Clipping W φ (|m.badRate|+12) B)
    (hfield : ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ N in atTop,
      Gauge.JetSafe W φ m B J R N)
    (hgu : ∀ᶠ N in atTop, Nonempty (Gauge W φ m B N))
    (hv : ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ a : Rules, ∀ᶠ N in atTop,
      Gain W φ m B J R (r.height φ d.s.β J) N a)
    (hreset : ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ {C : ℝ} (a₀ : Rules),
      LensWindow W φ m B J R α (observe W φ m B J R
        (observe W φ m.half B J R (observeTests W φ m B J R C α a₀)))) :
    TimedRuns φ W u d s m B r hu := by
  obtain ⟨C₀,h₀⟩ := eventually_atTop.mp (Tangent.Origin.window φ)
  obtain ⟨K,hK,hm,hk⟩ := alarm_budget s.beta hu
  have hk' : 8*(10*s.setup.δ)*K < 1/100 := by
    have hu' : s.setup.δ ≤ d.s.β := hd₁
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith only [hu'])
      (zero_le_one.trans hK)) hk
  have hu' : 2*d.s.β ≤ 1 := by linarith only [hu]
  have hw := Gauge.uniform W φ m g hh hb hd₁ hu hT
  have hwindows := gate_windows g hh hb hd₀ hd₁ hu hT hc hs'
  have hwindows₂ := (tendsto_id.const_mul_atTop (show (0:ℝ) < 2 by norm_num)).eventually hwindows
  refine ((h.and_eventually ((hfield.and hreset).and (Batch.scan_size φ d.s.β r hb))).and_eventually ((hwindows.and hwindows₂).and (hv.and (hw.and ((eventually_ge_atTop (40:ℝ)).and
    (eventually_gt_atTop (100*(radialPrice m P r+1)))))))).mono ?_
  rintro R ⟨⟨hR,⟨hfield,hreset⟩,hscan⟩,⟨hwindows,hwindows₂⟩,hv,hw,h₄₀,hprice⟩ b hb₁ hb₂ hb₃ hb₄
  obtain ⟨hbox,hsize⟩ := hscan b hb₁ hb₂
  rw [← hb₂] at hwindows hwindows₂ hv hw h₄₀ hprice hfield hreset
  refine ((hR b hb₁ hb₂ hb₃ hb₄).and_eventually (hfield.and hreset) |>.and_eventually ((hwindows.and hwindows₂).and (hv.and (hw.and
    ((eventually_gt_atTop b.M).and ((eventually_gt_atTop (massPrice φ B b.B)).and
    ((large_height φ r s.beta (2*b.B)).and (large_height φ r s.half.beta (2*b.B))))))))).mono ?_
  rintro J ⟨⟨⟨htensor,hJ⟩,hfield,hreset⟩,⟨hgate,hgate₂⟩,hg,hworks,hM,hprice',ha,hA⟩
  intro f hf K₀
  obtain ⟨e',he'⟩ := hhalf J
  have hp := Method.Half.range he' hs' hd₀ hA
  have data : Method.Tilt.Data W φ m 2 B J (4*(2*b.B)) r e' (|m.badRate|+12) :=
    ⟨hd₀,hs',hA,he',hp.bounds (by norm_num) hb g (by positivity) hc' hT hh hK hk' hm⟩
  obtain ⟨e,he,hmean⟩ := hpeel J
  obtain ⟨T,hT'⟩ := eventually_atTop.mp
    (radial_bound (by norm_num) hb g hh hK hk' hT he (hmean K hm))
  obtain ⟨K₁,δ₀,hδ,ht⟩ := ((htensor.tensor he hb g).trees he hb g).produce hb hu
  obtain ⟨K₂,X,hχ⟩ := timed_reading he hb g (b.pos.2.1.trans hM).le
    (by linarith only [hu]) b.B
  let k₀ := max (max K₀ K₁) (max (max 1 C₀) K₂)
  obtain ⟨a₀,C,hC,hK',hk,hd,hd',hr,⟨θ,hθ,hθ',hjets⟩,hm',htest⟩ := hJ f hf k₀ δ₀ hδ
  let a₁ := observeTests W φ m B J b.B C α a₀
  let a := observe W φ m.half B J b.B a₁
  let v := observe W φ m B J b.B a
  have hl : K₀ ≤ k₀ := (le_max_left _ _).trans (le_max_left _ _)
  have hl' : K₁ ≤ k₀ := (le_max_right _ _).trans (le_max_left _ _)
  have hl₂ : K₂ ≤ k₀ := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp ((le_max_left _ _).trans ((le_max_right _ _).trans hC))
  have ht' := ht v (hl'.trans hk) hd' b.B (hg v)
  have hfaces : ∀ᶠ N in atTop, TreeTests W φ m B J b.B N v r := by
    have hj : 0 < J := lt_trans (lt_of_lt_of_le zero_lt_one hb₃) hM
    filter_upwards [ht',hm',tube_eventually hgu hj b.pos.1 hprice',
      eventually_gt_atTop (0:ℝ)] with N hu' hi htu hn
    exact FaceTests.paired (hi.faces htu hb hu) hu' hn
  refine ⟨a,C,hl.trans hC,hK',hl.trans hk,hd,hr,
    ⟨θ,hθ,hθ',JetSampledTests.eventually_expanded hjets (zero_le_one.trans h₁) (h₀ C h₂ J) hfield⟩,
    TreeTests.generator W φ m g hb he v (hg v) hfaces,ht',?_⟩
  have hrays : ∀ᶠ N in atTop, GateRays W φ m B J b.B N v :=
    (gate_rays W φ m B J b.B).mono fun _ h => h a₁
  have hsing := hχ v (hl₂.trans hk) (hd.trans (by norm_num)) (hg v) ht'
  have hv : v.δ < 1/4 := lt_of_le_of_lt hd (by norm_num)
  have hguide := Batch.guide v hv hu' hd₀ hb norms hs u b hM hprice'
    g.profiles hbox hsize (hg v)
    (hworks.mono fun _ hw s => (hw s).1) hgate hgate₂ hrays data ha (hreset (C := C) a₀) hsing
  refine (htest.and_eventually (hguide.and (scale_tendsto.eventually
    ((eventually_ge_atTop (30/d.s.β)).and (eventually_ge_atTop T))))).mono ?_
  rintro k ⟨hk,hguide,hk',ht'⟩ w p A hreach hmount hsignals
  obtain ⟨z,hz,hgiven⟩ := hk w hreach hmount hsignals
  have hctl : Method.Vary.Control W φ m 2 B J b.B A k :=
    fun a ha' hrec => hT' _ (ht'.trans ha') a rfl hrec _ hprice
  have hh := hguide p w.canonical_standard f hf hsignals hreach hmount hk' hctl z hz hgiven
  have hhist := (hreach.continues (p.stamped f A z J)).shooting hf
    (by linarith only [ha,h₄₀]) hu' hk' hctl
  exact ⟨z,hz,hh.time hv hu' hd₀ hb norms hs hM hprice' (hg v)
    (hworks.mono fun _ hw s => (hw s).1) hgate hrays data ha hctl hf hsignals hhist⟩

end Critical.Trajectory.Chart
