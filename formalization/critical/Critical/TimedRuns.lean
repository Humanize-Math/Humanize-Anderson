import Critical.ReadRuns
import Critical.TransitTimeTests

/-! Selection using single-path observations at the entrance.
The mass and the displacement do not enter the timing condition. -/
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


def TimedRuns (B : ℝ) (r : Contact.Rates) (hu : d.s.β ≤ 1/100000000) : Prop :=
  ∃ᶠ R in atTop, ∀ b : MassBox φ, b.clip = B → b.B = R → 1 ≤ b.M →
    (∀ i, b.time i = Seed.micro (2+1) B i) →
    ∃ᶠ J in atTop,
      ∀ f, MeasuredFamily W φ m u B J (r.height φ d.s.β J) b f →
      ∀ K₀ : ℝ, ∃ (a : Rules) (C : ℝ), K₀ ≤ C ∧
        184*(1+C)*64 ≤ a.K ∧ K₀ ≤ a.K ∧ a.δ ≤ 1/400 ∧ a.c ≤ d.s.β/60 ∧
        (∃ θ > 0, θ ≤ 1/5000 ∧ ∀ᶠ N in atTop, ExpandedTests W φ m B J b.B N C θ a hu) ∧
        let v := observe W φ m B J b.B a
        (∀ᶠ N in atTop, GeneratorTests W φ m B J b.B N v r) ∧
        (∀ᶠ N in atTop, TimedTrees W φ m B J b.B N v r) ∧
        ∃ᶠ k in atTop, ∀ w : Batch W φ m B v k,
          let p := w.canonical
          let A := r.height φ d.s.β J
          p.Reached u J A f → (∀ v, p.Mounted v u J A f) →
          p.SignalTests u J A f →
          ∃ z : Batch.Transit, 8*v.accumulated ≤ z.D ∧ p.TimeTests f A z r u J

variable {φ W u d s m} {r : Contact.Rates}

variable [StandardBorelSpace Ω] [Nonempty Ω]

theorem TimedRuns.selected {hu : d.s.β ≤ 1/100000000}
    (h : TimedRuns φ W u d s m B r hu) (hb : 0 < B) (g : Alarm.Family m)
    (hpeel : ∀ J : ℝ, ∃ e : Method.TailRange, Method.PeelControl W φ s m 2 B J r e ∧
      ∀ K : ℝ, 1 < (d.s.β/6)^(1/4:ℝ)*K → Method.PrefixMode W φ s m 2 B J K r)
    (hhalf : ∀ J : ℝ, ∃ e : Method.TailRange, Method.PeelControl W φ s.half m.half 2 B J r e)
    (hs : SeedRange φ (Seed.copy W 0) d.s.β 2 B)
    (hs' : SeedRange φ (Seed.copy W 0) (d.s.β/2) 2 B)
    (hd₀ : d.s.β ≤ 10*s.δ) (hd₁ : s.δ ≤ d.s.β) (hh : 103 < m.H)
    (hT : TalentiSharpSobolev4) (norms : Collar.normalized m)
    (hc' : Alarm.OffBall.Clipping W φ (|m.badRate|+12) B)
    (hclip : Alarm.OffBall.Clipping W φ (Gauge.crudePrice m + 2) (B/2))
    (hcover : ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ N in atTop, Gauge.Covered W φ m B J R N)
    (hscarce : ∀ J : ℝ, Spatial.ScarceAt W φ m 2 B J (r.height φ d.s.β J))
    (hgauge : ∀ᶠ N in atTop, Nonempty (Gauge W φ m B N))
    (hv : ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ a : Rules, ∀ᶠ N in atTop,
      Gain W φ m B J R (r.height φ d.s.β J) N a) :
    SelectedReads φ W u d s m B r := by
  obtain ⟨C₀,h₀⟩ := eventually_atTop.mp (Tangent.Origin.window φ)
  obtain ⟨K,hK,hm,hk⟩ := alarm_budget s.beta hu
  have hk' : 8*(10*s.setup.δ)*K < 1/100 := by
    have hu' : s.setup.δ ≤ d.s.β := hd₁
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith only [hu'])
      (zero_le_one.trans hK)) hk
  have hu' : 2*d.s.β ≤ 1 := by linarith only [hu]
  have hw := Gauge.uniform W φ m g hh hb hd₁ hu hT
  have hx := (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop).const_mul_atTop
    (by norm_num : (0:ℝ) < 8)
  have he := hx.eventually (hw.and (Gauge.ridge_uniform W φ m g hh hb hd₁ hu hT))
  refine (h.and_eventually (he.and (hcover.and (hv.and (hw.and ((eventually_ge_atTop (40:ℝ)).and
    (eventually_gt_atTop (100*(radialPrice m P r+1))))))))).mono ?_
  rintro R ⟨hR,⟨hw',hri⟩,hcover,hv,hw,h₄₀,hprice⟩ b hb₁ hb₂ hb₃ hb₄
  rw [← hb₂] at hcover hv hw h₄₀ hprice hw' hri
  have hlarge := hw'.and (hri.and (large_height φ r s.half.beta (10*b.B)))
  refine ((hR b hb₁ hb₂ hb₃ hb₄).and_eventually (hlarge.and (hcover.and (hv.and (hw.and
    ((eventually_gt_atTop b.M).and ((eventually_gt_atTop (massPrice φ B b.B)).and
    ((large_height φ r s.beta (2*b.B)).and ((eventually_gt_atTop
      (Method.Half.threshold φ 2 B ((3/2)*b.B)+1)).and
      (large_height φ r s.half.beta (2*b.B))))))))))).mono ?_
  rintro J ⟨hJ,⟨hw',⟨H,hri⟩,hbig⟩,hcov,hg,hworks,hM,hprice',ha,hth,hA⟩ f hf
  have hj := hb₃.trans hM.le
  obtain ⟨e',he'⟩ := hhalf J
  have hp := Method.Half.range he' hs' hd₀ hA
  have data : Method.Tilt.Data W φ m 2 B J (4*(2*b.B)) r e' (|m.badRate|+12) :=
    ⟨hd₀,hs',hA,he',hp.bounds (by norm_num) hb g (by positivity) hc' hT hh hK hk' hm⟩
  have hp' := Method.Half.range he' hs' hd₀ hbig
  have data' : Method.Tilt.Data W φ m 2 B J (4*(10*b.B)) r e' (|m.badRate|+12) :=
    ⟨hd₀,hs',hbig,he',hp'.bounds (by norm_num) hb g (by positivity) hc' hT hh hK hk' hm⟩
  obtain ⟨e,he,hmean⟩ := hpeel J
  obtain ⟨T,hT'⟩ := eventually_atTop.mp
    (radial_bound (by norm_num) hb g hh hK hk' hT he (hmean K hm))
  obtain ⟨K₁,h₁⟩ := generator_signals b h₄₀ hu hb g he hgauge (hscarce J) hg hM hprice'
    (zero_le_one.trans hj) ha
  obtain ⟨K₂,Z,h₂⟩ := timed_reading he hb g (zero_le_one.trans hj)
    (by linarith only [hu]) b.B
  obtain ⟨a,C,hC,hK,hk,hd,hr,⟨θ,ht,hθ,hb'⟩,hm,htime,hw⟩ :=
    hJ f hf (max (max K₁ K₂) (max 1 C₀))
  obtain ⟨ha',ha''⟩ := max_le_iff.mp ((le_max_right _ _).trans hC)
  obtain ⟨hk₁,hk₂⟩ := max_le_iff.mp ((le_max_left _ _).trans hk)
  let v := observe W φ m B J b.B a
  have hgen := generate_expanded hu (zero_lt_one.trans_le hj) hgauge hclip hcov ha' hK hd hr
    ht hθ (h₀ C ha'') hb'
  have hv := h₁ a hk₁ hd hr hm
  have hδ : v.δ < 1/4 := lt_of_le_of_lt hd (by norm_num)
  have htop := Batch.sound_top v hδ hu' u hgauge b hM hprice' (hg v) data
    (by linarith only [b.pos.1]) ha
  have hreach := Batch.signal_reached v hδ hu' u hgauge b hM hprice' (hg v)
  have hreads := Batch.retained_reads v hδ hu' u hgauge b hM hprice' (hg v)
  have hout := Batch.outer_reads v hδ hu' u hgauge b hM hprice' (hg v)
    (h₂ v hk₂ (le_trans hd (by norm_num)) (hg v) htime)
  refine (hw.and_eventually (hgen.and (((hout.and hreads).and hreach).and (hv.and (htop.and (scale_tendsto.eventually
      ((eventually_ge_atTop (30/d.s.β)).and (eventually_ge_atTop T)))))))).mono ?_
  rintro k ⟨hk,⟨w⟩,⟨⟨houter,hread⟩,hreached⟩,hsig,htop,hk',ht'⟩
  let p := w.canonical
  let A := r.height φ d.s.β J
  have hh := hsig w u A f
  have hr := hreached p f hf hh
  have hctl : Method.Vary.Control W φ m 2 B J b.B A k :=
    fun a ha' hrec => hT' _ (ht'.trans ha') a rfl hrec _ hprice
  have hm := fun v => hr.mounted v hf (by linarith only [ha,h₄₀]) hu' hk' hctl
  obtain ⟨z,hz,htest⟩ := hk w hr hm hh
  have hhist := (hr.continues (p.stamped f A z J)).shooting hf
    (by linarith only [ha,h₄₀]) hu' hk' hctl
  have htune := htop p f hf hh hhist z hz
  have htest' := htest.read hr hu' hk' hM hctl ha (hworks.mono fun _ hw s => (hw s).1)
    (houter p f hf hh) hhist hb hf hs data norms
  have hfinal := htest'.final w.canonical_standard hr hu' hk' hM hctl ha
    (hworks.mono fun _ hw s => (hw s).1) hδ (hread p f hf hh) hhist htune hb hf hm hs data data'
    hj (by linarith only [hth]) norms (by linarith only [h₄₀]) hgauge
    (hw'.mono fun _ hv w => (hv w).1) hri
  exact ⟨v,w,z,hr,hfinal⟩

end Critical.Trajectory.Chart
