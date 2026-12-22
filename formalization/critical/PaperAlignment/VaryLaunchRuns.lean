import PaperAlignment.VaryEndpointTests
import Critical.FlightChecks
import Critical.RadialCalibration

/-! Keep the half-speed observation and the actual gain bound available
at the same constants as the selected walk. The launch comparison uses
both, even when the initial kinetic entry is anisotropic. -/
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



open MatrixStart

variable {ι : Type*} {l : Filter ι} {x : ι → VaryEndpoint.Frame}

def OpeningRuns (q : Seed.Plan d.s.β) (m : Method q.setup)
    (B : ℝ) (r : Contact.Rates) (l : Filter ι) (x : ι → VaryEndpoint.Frame) : Prop :=
  ∃ᶠ R in atTop, ∃ b : MassBox φ, b.clip = B ∧ b.B = R ∧ 1 ≤ b.M ∧
    (∀ i, b.time i = Seed.micro (2+1) B i) ∧
    ∃ᶠ J in atTop, ∀ K₀ : ℝ, ∃ a : Rules, K₀ ≤ a.K ∧ a.δ ≤ 1/400 ∧ a.c ≤ d.s.β/60 ∧
      let v := observe W φ m B J b.B a
      (∀ᶠ N in atTop, GeneratorTests W φ m B J b.B N v r) ∧
      (∀ᶠ N in atTop, TimedTrees W φ m B J b.B N v r) ∧
      (∃ a₁ : Rules, a = observe W φ m.half B J b.B a₁) ∧
      (∀ᶠ N in atTop, Gain W φ m B J b.B (r.height φ d.s.β J) N v) ∧
      LensWindow W φ m B J b.B α v ∧ Batch.StripTests W φ m B J b.B v ∧
      ∀ᶠ k in atTop, ∀ᶠ n in l, ∃ p : Walk W m B (x n) b k,
        p.Control J (r.height φ d.s.β J) (|u|+1) v

variable {φ W u d s m} {r : Contact.Rates}


theorem PreparedFlight.opening_runs
    (hw : VaryEndpoint.Window l u (fun n => (x n).i) (fun n => (x n).G))
    (hstart : ∀ᶠ n in l, Seed.Start φ (Seed.copy W 0) s.setup (2+1) B (x n).i.length (x n).i)
    (hbox : ∀ᶠ R in atTop, ∃ b : MassBox φ, b.clip = B ∧ b.B = R ∧ 1 ≤ b.M ∧
          (∀ i, b.time i = Seed.micro (2+1) B i) ∧
          ∀ᶠ J in atTop,
            let A := r.height φ d.s.β J
            6*b.B ≤ A ∧ b.M < J ∧ (∃ f, MeasuredFamily W φ m u B J A b f) ∧
              ∀ᶠ k in atTop, 30/d.s.β ≤ scale k ∧ Method.Vary.Control W φ m 2 B J b.B A k)
     (hu : d.s.β ≤ 1/100000000)
    (h : PreparedFlight φ W u d s m B r) (hb : 0 < B) (g : Alarm.Family m)
    (hpeel : ∀ J : ℝ, ∃ e : Method.TailRange, Method.PeelControl W φ s m 2 B J r e ∧
      ∀ K : ℝ, 1 < (d.s.β/6)^(1/4:ℝ)*K → Method.PrefixMode W φ s m 2 B J K r)
    (hd₀ : d.s.β ≤ 10*s.δ) (hd₁ : s.δ ≤ d.s.β) (hh : 103 < m.H)
    (hT : TalentiSharpSobolev4)
    (hscarce : ∀ J : ℝ, Spatial.ScarceAt W φ m 2 B J (r.height φ d.s.β J))
    (hgauge : ∀ᶠ N in atTop, Nonempty (Gauge W φ m B N))
    (hv : ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ a : Rules, ∀ᶠ N in atTop,
      Gain W φ m B J R (r.height φ d.s.β J) N a)
    (hreset : ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ {C : ℝ} (a₀ : Rules),
      LensWindow W φ m B J R α (observe W φ m B J R
        (observe W φ m.half B J R (observeEnd W φ m B J R C α a₀)))) :
    OpeningRuns φ W u d s m B r l x := by
  obtain ⟨K,hK,hm,hk⟩ := alarm_budget s.beta hu
  have hk' : 8*(10*s.setup.δ)*K < 1/100 := by
    have hu' : s.setup.δ ≤ d.s.β := hd₁
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith only [hu'])
      (zero_le_one.trans hK)) hk
  refine ((h.and_eventually hreset).and_eventually (hbox.and (hv.and ((eventually_ge_atTop (40:ℝ)).and
    (eventually_gt_atTop (100*(radialPrice m P r+1))))))).mono ?_
  rintro R ⟨⟨hR,hreset⟩,⟨b,hb₁,hb₂,hb₃,hb₄,hJ⟩,hv,h₄₀,hprice⟩
  rw [← hb₂] at hreset hv h₄₀ hprice
  refine ⟨b,hb₁,hb₂,hb₃,hb₄,(((hR b hb₁ hb₂ hb₃ hb₄).and_eventually hreset).and_eventually
    (hJ.and (hv.and ((eventually_gt_atTop (massPrice φ B b.B)).and
      (large_height φ r s.beta (2*b.B)))))).mono ?_⟩
  rintro J ⟨⟨⟨htensor,hJ'⟩,hreset⟩,⟨hwide,hM,⟨f,hf⟩,hcontrol⟩,hg,hprice',ha⟩ K₀
  obtain ⟨e,he,hmean⟩ := hpeel J
  have hin := MatrixStart.physical_launch hw hd₀ hstart hb g hh hK hk' hT he (hmean K hm)
    b hb₁ hb₄ hM hprice (by linarith only [hwide,h₄₀])
  obtain ⟨K₁,h₁⟩ := matrix_signals hw b h₄₀ hu hb g he hgauge (hscarce J) hg hM hprice'
    (zero_le_one.trans (hb₃.trans hM.le)) ha hin (hcontrol.mono fun _ h => h.2)
  obtain ⟨K₂,δ₀,hδ,ht⟩ := ((htensor.tensor he hb g).trees he hb g).produce hb hu
  let k₀ := max (max K₀ K₁) K₂
  obtain ⟨a₀,C,_,_,hk,hd,hd',hr,hloc,hm',htest⟩ := hJ' f hf k₀ δ₀ hδ
  let a₁ := observeEnd W φ m B J b.B C α (observeBoth W φ m B J b.B a₀)
  let a := observe W φ m.half B J b.B a₁
  let v := observe W φ m B J b.B a
  obtain ⟨hkk,hk₂⟩ := max_le_iff.mp hk
  obtain ⟨hk₀,hk₁⟩ := max_le_iff.mp hkk
  have ht' := ht v hk₂ hd' b.B (hg v)
  have hfaces : ∀ᶠ N in atTop, TreeTests W φ m B J b.B N v r := by
    have hj : 0 < J := lt_trans (lt_of_lt_of_le zero_lt_one hb₃) hM
    filter_upwards [ht',hm',tube_eventually hgauge hj b.pos.1 hprice',
      eventually_gt_atTop (0:ℝ)] with N hu' hi htu hn
    exact FaceTests.paired (hi.faces htu hb hu) hu' hn
  have hgen := TreeTests.generator W φ m g hb he v (hg v) hfaces
  exact ⟨a,hk₀,hd,hr,hgen,ht',⟨a₁,rfl⟩,hg v,hreset (C := C) (observeBoth W φ m B J b.B a₀),
    htest,h₁ a hk₁ hd hr hgen hloc⟩

end Critical.Trajectory.Chart
