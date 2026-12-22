import Critical.PairRuns
import Critical.StillChecks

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


def PreparedPair (B : ℝ) (r : Contact.Rates) (hu : d.s.β ≤ 1/100000000) : Prop :=
  ∃ᶠ R in atTop, ∀ b : MassBox φ, b.clip = B → b.B = R → 1 ≤ b.M →
    (∀ i, b.time i = Seed.micro (2+1) B i) →
    ∃ᶠ J in atTop, Gauge.BoxControl W φ m B J r ∧
      ∀ f, MeasuredFamily W φ m u B J (r.height φ d.s.β J) b f →
      ∀ K₀ : ℝ, ∀ δ₀ > (0:ℝ), ∃ (a₀ : Rules) (C : ℝ),
        let a := observe W φ m.half B J b.B (observeEnd W φ m B J b.B C α (observeBoth W φ m B J b.B a₀))
        K₀ ≤ C ∧
        184*(1+C)*64 ≤ a.K ∧ K₀ ≤ a.K ∧ a.δ ≤ 1/400 ∧ a.δ ≤ δ₀ ∧ a.c ≤ d.s.β/60 ∧
        (∃ θ > 0, θ ≤ 1/5000 ∧ ∀ᶠ N in atTop, JetSampledTests W φ m B J b.B N C θ a hu) ∧
        let v := observe W φ m B J b.B a
        (∀ᶠ N in atTop, MovingChecks W φ m B J b.B N v) ∧
        Batch.StripTests W φ m B J b.B v

variable {φ W u d s m} {r : Contact.Rates}

theorem PairSlopeRuns.prepare {hu : d.s.β ≤ 1/100000000}
    (h : PairSlopeRuns φ W u d s m B r hu) (hb : 0 < B) (g : Alarm.Family m)
    (hpeel : ∀ J : ℝ, ∃ e : Method.TailRange, Method.PeelControl W φ s m 2 B J r e)
    (hsc : ∀ J : ℝ, Spatial.ScarceAt W φ m 2 B J (r.height φ d.s.β J))
    (hG : ∀ᶠ N in atTop, Nonempty (Gauge W φ m B N))
    (hclip : Alarm.OffBall.Clipping W φ (Gauge.crudePrice m+2) (B/2))
    (hcore : ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ N in atTop, Gauge.Core W φ m B J R N)
    (hfield : ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ N in atTop,
      Gauge.StrongSafe W φ m B J R N)
    (hv : ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ a : Rules, ∀ᶠ N in atTop,
      Gain W φ m B J R (r.height φ d.s.β J) N a) :
    PreparedPair φ W u d s m B r hu := by
  obtain ⟨C₀,h₀⟩ := eventually_atTop.mp (Tangent.Origin.window φ)
  have hdouble : Tendsto (fun R : ℝ => 2*R) atTop atTop :=
    (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop).const_mul_atTop (by norm_num)
  refine (h.and_eventually (hv.and (hfield.and (hcore.and
    ((hdouble.eventually hv).and (eventually_ge_atTop (40:ℝ))))))).mono ?_
  rintro R ⟨hR,hv,hf',ht',hv',hlarge⟩ b hb₁ hb₂ hb₃ hb₄
  rw [← hb₂] at hv hf' ht' hv' hlarge
  refine ((hR b hb₁ hb₂ hb₃ hb₄).and_eventually (hv.and (hf'.and (ht'.and (hv'.and
    (large_height φ r s.beta (3*b.B))))))).mono ?_
  rintro J ⟨hJ,hg,hf,ht',hg',hU⟩
  obtain ⟨e,he⟩ := hpeel J
  refine ⟨Gauge.box_control he hb g,?_⟩
  intro f hf' K₀ δ₀ hδ
  obtain ⟨c₁,K₁,hc₁,hsc₁⟩ := Gauge.screen_diff he hb hu g
  obtain ⟨K₂,hshift⟩ := Gauge.shift_order he hb hu g
  obtain ⟨K₃,hrate⟩ := Gauge.shift_rate he hb hu g
  obtain ⟨X,hX⟩ := Gauge.physical_diagonal he hb hu g hclip
  obtain ⟨C,K,δ,c,hk,hd,hc,hC,hK,hk',hd',hd₀,hr,hr',⟨θ,ht,hθ,hb'⟩,hw⟩ :=
    hJ f hf' (max (max K₀ (max K₁ (max K₂ K₃))) (max X (max C₀ 24)))
      (min δ₀ (min c₁ (d.s.β/960))) (lt_min hδ (lt_min hc₁ (div_pos s.beta (by norm_num))))
  let a₀ := Gauge.physicalRule W φ m B J b.B hk hd hc
  let a := Gauge.wideInstrument W φ m B J b.B hk hd hc C α
  let v := observe W φ m B J b.B a
  obtain ⟨hk₀,hk₁,hk₂,hk₃⟩ := show K₀ ≤ K ∧ K₁ ≤ K ∧ K₂ ≤ K ∧ K₃ ≤ K by
    simpa only [max_le_iff] using ((le_max_left _ _).trans hk')
  refine ⟨a₀,C,(le_max_left _ _).trans ((le_max_left _ _).trans hC),hK,hk₀,hd',
    hd₀.trans (min_le_left _ _),hr,⟨θ,ht,hθ,?_⟩,?_,hw⟩
  · obtain ⟨hC₀,h₂₄⟩ := max_le_iff.mp ((le_max_right X _).trans ((le_max_right _ _).trans hC))
    filter_upwards [hb',hf,h₀ C hC₀ J,Gauge.base_window φ d.s.β J,
      Gauge.first_columns W φ m g.profiles B J hu,
      Gauge.matrix_covariance_column W φ m g.profiles B J hu,
      Gauge.read_cost W φ m g.profiles B J hu] with N h h₁ h₂ h₃ h₄ h₅ h₆
    exact (h.read h₁ h₂₄ h₂ h₃ h₄ h₅).jet h₁.jet h₆
  have hh : v.c ≤ d.s.β/960 := (hr'.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hx : X ≤ v.K := (le_max_left _ _).trans ((le_max_right _ _).trans hk')
  have hc' : 4*v.c ≤ d.s.β/240 := by linarith only [hh]
  have hval := Gauge.boundary_values hb hu g hlarge
    (by linarith only [hU]) hG (hsc J) (hg' v)
  have hs := hsc₁ (a:=v) hk₁ ((hr'.trans (min_le_right _ _)).trans (min_le_left _ _))
  filter_upwards [hX (r:=v) hx (by linarith only [hh,hu]) b.B,hg v,hval,ht',
    Gauge.wide_physical_tests (W:=W) (φ:=φ) (m:=m) (B:=B) (J:=J) (R:=b.B) hk hd hc C α,
    hs,hshift,hrate (r:=v) hk₃,eventually_gt_atTop (0:ℝ)]
    with N hn hg₁ h₁ ht₁ htest hs₁ hs₂ hs₃ hN
  have hval' : Gauge.BoundaryValues W φ m B J b.B N (Real.exp (-(4*v.c*N))) := by
    intro A M L g' v' x hA hM hL hu hx hp
    obtain ⟨hvar,hmat⟩ := h₁ g' v' hA hM hL hu hx hp
    have hfee := Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hc' hN.le))
    exact ⟨hvar.trans hfee,fun i l => (hmat i l).trans hfee⟩
  exact (hn hg₁ hval' ht₁ htest).checks hN (hs₃ hg₁) (hs₁ hg₁ hval') (hs₂ (a:=v) hk₂ hg₁)

variable [StandardBorelSpace Ω] [Nonempty Ω]

theorem PreparedPair.timed {hu : d.s.β ≤ 1/100000000}
    (h : PreparedPair φ W u d s m B r hu) (hb : 0 < B) (g : Alarm.Family m)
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
        (observe W φ m.half B J R (observeEnd W φ m B J R C α a₀))))
    (hclip₁ : Alarm.OffBall.Clipping W φ (Gauge.crudePrice m.half + 2) (B/2))
    (hcore₁ : ∀ᶠ H in atTop, ∀ᶠ J in atTop, ∀ᶠ N in atTop, Gauge.Core W φ m.half B J H N)
    (hsup : ∀ᶠ N in atTop, ∀ v : Gauge W φ m.half B N, v.Supplied)
    (hwin : ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ N in atTop, GateWindow W φ m.half B J R N) :
    TimedRuns φ W u d s m B r hu := by
  obtain ⟨C₀,h₀⟩ := eventually_atTop.mp (Tangent.Origin.window φ)
  obtain ⟨K,hK,hm,hk⟩ := alarm_budget s.beta hu
  have hk' : 8*(10*s.setup.δ)*K < 1/100 := by
    have hu' : s.setup.δ ≤ d.s.β := hd₁
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith only [hu'])
      (zero_le_one.trans hK)) hk
  have hu' : 2*d.s.β ≤ 1 := by linarith only [hu]
  have hw := Gauge.uniform W φ m g hh hb hd₁ hu hT
  have hlevel := Gauge.level_windows W φ m g norms hh hb hd₁ hu hT hc hc'
  have hwindows := gate_windows g hh hb hd₀ hd₁ hu hT hc hs'
  have hwindows₂ := (tendsto_id.const_mul_atTop (show (0:ℝ) < 2 by norm_num)).eventually hwindows
  refine (((h.and_eventually hlevel).and_eventually ((hfield.and (hreset.and hwin)).and (Batch.scan_size φ d.s.β r hb))).and_eventually ((hwindows.and hwindows₂).and (hv.and (hw.and ((eventually_ge_atTop (40:ℝ)).and
    (eventually_gt_atTop (100*(radialPrice m P r+1)))))))).mono ?_
  rintro R ⟨⟨⟨hR,hlevel⟩,⟨hfield,hreset,hwin⟩,hscan⟩,⟨hwindows,hwindows₂⟩,hv,hw,h₄₀,hprice⟩ b hb₁ hb₂ hb₃ hb₄
  obtain ⟨hbox,hsize⟩ := hscan b hb₁ hb₂
  rw [← hb₂] at hwindows hwindows₂ hv hw h₄₀ hprice hfield hreset hwin hlevel
  refine ((hR b hb₁ hb₂ hb₃ hb₄).and_eventually (hfield.and (hreset.and (hwin.and
    (eventually_gt_atTop (Method.Half.threshold φ 2 B ((3/2)*b.B) + 1))))) |>.and_eventually ((hwindows.and hwindows₂).and (hv.and (hw.and
    ((eventually_gt_atTop b.M).and ((eventually_gt_atTop (massPrice φ B b.B)).and
    ((large_height φ r s.beta (2*b.B)).and (large_height φ r s.half.beta (2*b.B))))))))).mono ?_
  rintro J ⟨⟨⟨htensor,hJ⟩,hfield,hreset,hgate',hj'⟩,⟨hgate,hgate₂⟩,hg,hworks,hM,hprice',ha,hA⟩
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
  let a₁ := observeEnd W φ m B J b.B C α (observeBoth W φ m B J b.B a₀)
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
  have hsight := both_sights W φ m B J b.B C α a₀
  have hguide := Batch.pair_guide v hv hu' hu hd₀ hb norms hs u b hM hprice'
    (hb₃.trans hM.le) (by linarith only [hj'])
    hclip₁ hcore₁ hsup hlevel g.profiles hbox hsize (hg v)
    (hworks.mono fun _ hw s => (hw s).1) hgate hgate₂ hrays hgate' hsight data ha (hreset (C := C) (observeBoth W φ m B J b.B a₀)) hsing
  refine (hguide.and (scale_tendsto.eventually
    ((eventually_ge_atTop (30/d.s.β)).and (eventually_ge_atTop T)))).frequently.mono ?_
  rintro k ⟨hguide,hk',ht'⟩ w p A hreach hmount hsignals
  obtain ⟨z,hz,hη,hσ⟩ := Batch.transit_choice v s
  have hctl : Method.Vary.Control W φ m 2 B J b.B A k :=
    fun a ha' hrec => hT' _ (ht'.trans ha') a rfl hrec _ hprice
  have hh := hguide p w.canonical_standard f hf hsignals hreach hmount hk' hctl z hz ⟨hη,hσ,htest⟩
  have hhist := (hreach.continues (p.stamped f A z J)).shooting hf
    (by linarith only [ha,h₄₀]) hu' hk' hctl
  exact ⟨z,hz,hh.time hv hu' hd₀ hb norms hs hM hprice' (hg v)
    (hworks.mono fun _ hw s => (hw s).1) hgate hrays data ha hctl hf hsignals hhist⟩

end Critical.Trajectory.Chart
