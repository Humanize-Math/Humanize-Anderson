import PaperAlignment.VaryCrossSelect
import PaperAlignment.VaryLaunchRuns
import PaperAlignment.VaryEndpointRouteResult

/-! Synchronize the canonical and moving paths at the level of the
prepared flight. The two signal thresholds are both paid before the
common rule and all of its measured fields are selected. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1900000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

  (u : ℝ) {α ρ B : ℝ} (d : LocalPlan (α/2))
  (s : Seed.Plan d.s.β) (m : Method s.setup)

open Method.MeanPath Method.Vary

open MatrixStart
/-- Both arrays are on one set of measurement parameters. The standard
array is valid for each bounded translation window. -/
def CrossRoutes (B : ℝ) (x : ℕ → VaryEndpoint.Frame) (c : ℕ → ℝ) : Prop :=
  ∃ (b : MassBox φ) (J A : ℝ) (r : Rules) (k : ℕ)
    (p : Batch W φ m B r k) (f : ∀ i, Option (Launch W i b)) (z : Batch.Transit),
    let v := p.installed f A z J
    p.CrossBase f A z J u ∧
    ∃ (l : ℕ) (Z : ℕ → ℕ → Record.Box) (D : ℝ),
      RouteDirect φ W m B b l J A (|u|+1) r x c Z ∧ RouteApprox φ W x c Z α r D ∧
      (∀ᶠ j in atTop, ∀ᶠ n in atTop,
        v.Started φ W d B s m ((3/2)*b.B) (v.point (j+1) (Z n (j+1))) j ∧
        v.LowError φ W d B s m (Z n) j ∧ v.WindowFacts φ W d B s m (Z n) j)

variable {φ W u d s m} {r : Contact.Rates} [StandardBorelSpace Ω] [Nonempty Ω]
  {x : ℕ → VaryEndpoint.Frame} {c : ℕ → ℝ} {ν : Law}

theorem PreparedFlight.cross_routes
    (hw : VaryEndpoint.Window atTop u (fun n => (x n).i) (fun n => (x n).G))
    (hstart : ∀ᶠ n in atTop, Seed.Start φ (Seed.copy W 0) s.setup (2+1) B (x n).i.length (x n).i)
    (hbox : ∀ᶠ R in atTop, ∃ b : MassBox φ, b.clip = B ∧ b.B = R ∧ 1 ≤ b.M ∧
          (∀ i, b.time i = Seed.micro (2+1) B i) ∧
          ∀ᶠ J in atTop,
            let A := r.height φ d.s.β J
            6*b.B ≤ A ∧ b.M < J ∧ (∃ f, MeasuredFamily W φ m u B J A b f) ∧
              ∀ᶠ k in atTop, 30/d.s.β ≤ scale k ∧ Method.Vary.Control W φ m 2 B J b.B A k)
    (hν : Tendsto (fun n => (x n).law φ W (c n)) atTop (𝓝 ν)) (hpos : 0 < Critical.score ν)
    (hα : 0 < α) (hα' : 20*α ≤ 1) (hready : m.ReadyBasis φ (2+1) B)
    (hfixed : FixedRange φ W d 2 B)
    (hexit : ExitRange φ W (d.s.β/2/2) B)
    (hquart : ∀ J : ℝ, ∃ e : Method.TailRange, Method.PeelControl W φ s.half.half m.half.half 2 B J r e ∧
      ∀ K : ℝ, 1 < (d.s.β/2/2/6)^(1/4:ℝ)*K →
        Method.PrefixMode W φ s.half.half m.half.half 2 B J K r)
    (hscarce : ∀ J : ℝ, Spatial.ScarceAt W φ m 2 B J (r.height φ d.s.β J))
    (hu : d.s.β ≤ 1/100000000)
    (h : PreparedFlight φ W u d s m B r) (hb : 0 < B) (g : Alarm.Family m)
    (hpeel : ∀ J : ℝ, ∃ e : Method.TailRange, Method.PeelControl W φ s m 2 B J r e ∧
      ∀ K : ℝ, 1 < (d.s.β/6)^(1/4:ℝ)*K → Method.PrefixMode W φ s m 2 B J K r)
    (hhalf : ∀ J : ℝ, ∃ e : Method.TailRange, Method.PeelControl W φ s.half m.half 2 B J r e)
    (hs : SeedRange φ (Seed.copy W 0) d.s.β 2 B)
    (hs' : SeedRange φ (Seed.copy W 0) (d.s.β/2) 2 B)
    (hd₀ : d.s.β ≤ 10*s.δ) (hd₁ : s.δ ≤ d.s.β) (hh : 103 < m.H)
    (hT : TalentiSharpSobolev4) (norms : Collar.normalized m)
    (hc : Alarm.OffBall.Clipping W φ 64 B)
    (hc' : Alarm.OffBall.Clipping W φ (|m.badRate|+12) B)
    (hgu : ∀ᶠ N in atTop, Nonempty (Gauge W φ m B N))
    (hv : ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ a : Rules, ∀ᶠ N in atTop,
      Gain W φ m B J R (r.height φ d.s.β J) N a)
    (hreset : ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ {C : ℝ} (a₀ : Rules),
      LensWindow W φ m B J R α (observe W φ m B J R
        (observe W φ m.half B J R (observeEnd W φ m B J R C α a₀))))
    (hclip₁ : Alarm.OffBall.Clipping W φ (Gauge.crudePrice m.half + 2) (B/2))
    (hcore₁ : ∀ᶠ H in atTop, ∀ᶠ J in atTop, ∀ᶠ N in atTop, Gauge.Core W φ m.half B J H N)
    (hsup : ∀ᶠ N in atTop, ∀ v : Gauge W φ m.half B N, v.Supplied)
    : CrossRoutes φ W u d s m B x c := by
  have hw₀ := hw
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
  have hx := (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop).const_mul_atTop
    (by norm_num : (0:ℝ) < 8)
  have he := hx.eventually (hw.and (Gauge.ridge_uniform W φ m g hh hb hd₁ hu hT))
  obtain ⟨R,⟨⟨hR,hlevel⟩,hreset,hscan⟩,⟨hwindows,hwindows₂⟩,hv,hw,h₄₀,hprice,
      ⟨hw',hri⟩,⟨b,hb₁,hb₂,hb₃,hb₄,hJbox⟩⟩ :=
    (((h.and_eventually hlevel).and_eventually (hreset.and (Batch.scan_size φ d.s.β r hb))).and_eventually
      ((hwindows.and hwindows₂).and (hv.and (hw.and ((eventually_ge_atTop (40:ℝ)).and
      ((eventually_gt_atTop (100*(radialPrice m P r+1))).and (he.and hbox))))))).exists
  obtain ⟨hbox,hsize⟩ := hscan b hb₁ hb₂
  rw [← hb₂] at hwindows hwindows₂ hv hw h₄₀ hprice hreset hlevel hw' hri
  have hlarge := hw'.and (hri.and (large_height φ r s.half.beta (10*b.B)))
  obtain ⟨J,⟨⟨htensor,hJ⟩,hreset,hj'⟩,⟨hgate,hgate₂⟩,hg,hworks,hprice',ha,hA,
      ⟨hw',⟨H,hri⟩,hbig⟩,⟨hwide,hM,⟨f,hf⟩,hcontrol⟩⟩ :=
    (((hR b hb₁ hb₂ hb₃ hb₄).and_eventually (hreset.and
      (eventually_gt_atTop (Method.Half.threshold φ 2 B ((3/2)*b.B) + 1)))).and_eventually
      ((hwindows.and hwindows₂).and (hv.and (hw.and
        ((eventually_gt_atTop (massPrice φ B b.B)).and ((large_height φ r s.beta (2*b.B)).and
        ((large_height φ r s.half.beta (2*b.B)).and (hlarge.and hJbox)))))))).exists
  have hj := hb₃.trans hM.le
  obtain ⟨e',he'⟩ := hhalf J
  have hp := Method.Half.range he' hs' hd₀ hA
  have data : Method.Tilt.Data W φ m 2 B J (4*(2*b.B)) r e' (|m.badRate|+12) :=
    ⟨hd₀,hs',hA,he',hp.bounds (by norm_num) hb g (by positivity) hc' hT hh hK hk' hm⟩
  have hp' := Method.Half.range he' hs' hd₀ hbig
  have data' : Method.Tilt.Data W φ m 2 B J (4*(10*b.B)) r e' (|m.badRate|+12) :=
    ⟨hd₀,hs',hbig,he',hp'.bounds (by norm_num) hb g (by positivity) hc' hT hh hK hk' hm⟩
  obtain ⟨e,he,hmean⟩ := hpeel J
  have hin := MatrixStart.physical_launch hw₀ hd₀ hstart hb g hh hK hk' hT he (hmean K hm)
    b hb₁ hb₄ hM hprice (by linarith only [hwide,h₄₀])
  obtain ⟨K₃,h₃⟩ := matrix_signals hw₀ b h₄₀ hu hb g he hgu (hscarce J) hg hM hprice'
    (zero_le_one.trans hj) ha hin (hcontrol.mono fun _ h => h.2)
  obtain ⟨K₄,h₄⟩ := generator_signals b h₄₀ hu hb g he hgu (hscarce J) hg hM hprice'
    (zero_le_one.trans hj) ha
  let K₀ := max K₃ K₄
  obtain ⟨K₁,δ₀,hδ,ht⟩ := ((htensor.tensor he hb g).trees he hb g).produce hb hu
  obtain ⟨K₂,_,hχ⟩ := timed_reading he hb g (b.pos.2.1.trans hM).le
    (by linarith only [hu]) b.B
  let k₀ := max (max K₀ K₁) K₂
  obtain ⟨a₀,C,_,_,hk,hd,hd',hr,hloc,hm',htest⟩ := hJ f hf k₀ δ₀ hδ
  let a₁ := observeEnd W φ m B J b.B C α (observeBoth W φ m B J b.B a₀)
  let a := observe W φ m.half B J b.B a₁
  let v := observe W φ m B J b.B a
  have hl : K₀ ≤ k₀ := (le_max_left _ _).trans (le_max_left _ _)
  have hl' : K₁ ≤ k₀ := (le_max_right _ _).trans (le_max_left _ _)
  have hl₂ : K₂ ≤ k₀ := le_max_right _ _
  have ht' := ht v (hl'.trans hk) hd' b.B (hg v)
  have hfaces : ∀ᶠ N in atTop, TreeTests W φ m B J b.B N v r := by
    have hj : 0 < J := lt_trans (lt_of_lt_of_le zero_lt_one hb₃) hM
    filter_upwards [ht',hm',tube_eventually hgu hj b.pos.1 hprice',
      eventually_gt_atTop (0:ℝ)] with N hu' hi htu hn
    exact FaceTests.paired (hi.faces htu hb hu) hu' hn
  have hgen := TreeTests.generator W φ m g hb he v (hg v) hfaces
  obtain ⟨hk₃,hk₄⟩ := max_le_iff.mp (hl.trans hk)
  have hwalk := h₃ a hk₃ hd hr hgen hloc
  have hsignal := h₄ a hk₄ hd hr hgen
  have hrays : ∀ᶠ N in atTop, GateRays W φ m B J b.B N v :=
    (gate_rays W φ m B J b.B).mono fun _ h => h a₁
  have hsing := hχ v (hl₂.trans hk) (hd.trans (by norm_num)) (hg v) ht'
  have hv : v.δ < 1/4 := lt_of_le_of_lt hd (by norm_num)
  have hsight := both_sights W φ m B J b.B C α a₀
  have hwork := hworks.mono fun _ hw s => (hw s).1
  have hwork' := hw'.mono fun _ hw s => (hw s).1
  have hstage := gate_stage v hv hu' hd₀ (b.pos.2.1.trans hM) b.pos.1 hprice'
    hgu (hg v) hwork hgate hrays (4+2*|u|)
  have hlens := hreset (C := C) (observeBoth W φ m B J b.B a₀)
  let A := r.height φ d.s.β J
  obtain ⟨k,p,z,hσ,hbase⟩ := Batch.cross_select hv hu' hu hj (by linarith only [hj'])
    hd₀ hb norms hclip₁ hcore₁ hsup hlevel hbox hsize hs hM hprice' (hg v) hwork
    hgate hgate₂ hrays hsight hstage data ha data' hwork' hri hα hα' hlens hsing hloc
    hcontrol hf (hsignal.mono fun _ hh w => hh w u A f) htest
  obtain ⟨hρ,hβ⟩ := lt_min_iff.mp hσ
  exact ⟨b,J,A,v,k,p,f,z,hbase,route_result (p.installed f A z J) d hw₀ hν hpos
    hα hα' hu hd₀ hd₁ hh g hready hT hfixed hexit hquart ⟨hbox,hsize⟩ hM hwide data
    hlens hstage hwalk rfl (fun _ => rfl) z.decay (hρ.trans (half_lt_self v.rate)) hβ⟩

end Critical.Trajectory.Chart
