import Critical.GridRuns
import Critical.MeterRegularAllowed
import Critical.ClockDiagonalComplete
import Critical.OriginSlopeSample

/-! The reference derivatives, the diagonal measurements, and the
three initial covariance columns are supplied by the actual model. -/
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


def SlopeRuns (B : ℝ) (r : Contact.Rates) (hu : d.s.β ≤ 1/100000000) : Prop :=
  ∃ᶠ R in atTop, ∀ b : MassBox φ, b.clip = B → b.B = R → 1 ≤ b.M →
    (∀ i, b.time i = Seed.micro (2+1) B i) →
    ∃ᶠ J in atTop, ∀ f, MeasuredFamily W φ m u B J (r.height φ d.s.β J) b f →
      ∀ K₀ : ℝ, ∀ δ₀ > (0:ℝ), ∃ (C K δ c : ℝ) (hk : 1280 ≤ K) (hd : 0 < δ) (hc : 0 < c),
        let a := Gauge.instrument W φ m B J b.B hk hd hc C α
        K₀ ≤ C ∧
        184*(1+C)*64 ≤ a.K ∧ K₀ ≤ a.K ∧ a.δ ≤ 1/400 ∧ a.δ ≤ δ₀ ∧ a.c ≤ d.s.β/60 ∧ a.c ≤ δ₀ ∧
        (∃ θ > 0, θ ≤ 1/5000 ∧ ∀ᶠ N in atTop, SlopeSampledTests W φ m B J b.B N C θ a hu) ∧
        let v := observe W φ m B J b.B a
        ∃ᶠ k in atTop, ∀ w : Batch W φ m B v k,
          let p := w.canonical
          let A := r.height φ d.s.β J
          p.Reached u J A f → (∀ v, p.Mounted v u J A f) →
          p.SignalTests u J A f →
          ∃ z : Batch.Transit, 8*v.accumulated ≤ z.D ∧ p.SegmentTests f A z r u J

variable {φ W u d s m} {r : Contact.Rates}

theorem SlopeRuns.grid {hu : d.s.β ≤ 1/100000000}
    (h : SlopeRuns φ W u d s m B r hu) (hb : 0 < B) (g : Alarm.Family m)
    (hpeel : ∀ J : ℝ, ∃ e : Method.TailRange, Method.PeelControl W φ s m 2 B J r e)
    (hsc : ∀ J : ℝ, Spatial.ScarceAt W φ m 2 B J (r.height φ d.s.β J))
    (hG : ∀ᶠ N in atTop, Nonempty (Gauge W φ m B N))
    (hclip : Alarm.OffBall.Clipping W φ (Gauge.crudePrice m+2) (B/2))
    (hcore : ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ N in atTop, Gauge.Core W φ m B J R N)
    (hfield : ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ N in atTop,
      Gauge.StrongSafe W φ m B J R N)
    (hv : ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ a : Rules, ∀ᶠ N in atTop,
      Gain W φ m B J R (r.height φ d.s.β J) N a) :
    GridRuns φ W u d s m B r hu := by
  obtain ⟨C₀,h₀⟩ := eventually_atTop.mp (Tangent.Origin.window φ)
  have hdouble : Tendsto (fun R : ℝ => 2*R) atTop atTop :=
    (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop).const_mul_atTop (by norm_num)
  refine (h.and_eventually (hv.and (hfield.and (hcore.and
    ((hdouble.eventually hv).and (eventually_ge_atTop (40:ℝ))))))).mono ?_
  rintro R ⟨hR,hv,hf',ht',hv',hlarge⟩ b hb₁ hb₂ hb₃ hb₄
  rw [← hb₂] at hv hf' ht' hv' hlarge
  refine ((hR b hb₁ hb₂ hb₃ hb₄).and_eventually (hv.and (hf'.and (ht'.and (hv'.and
    (large_height φ r s.beta (3*b.B))))))).mono ?_
  rintro J ⟨hJ,hg,hf,ht',hg',hU⟩ f hf' K₀ δ₀ hδ
  obtain ⟨e,he⟩ := hpeel J
  obtain ⟨X,hX⟩ := Gauge.physical_diagonal he hb hu g hclip
  obtain ⟨C,K,δ,c,hk,hd,hc,hC,hK,hk',hd',hd₀,hr,hr',⟨θ,ht,hθ,hb'⟩,hw⟩ :=
    hJ f hf' (max K₀ (max X (max C₀ 24))) (min δ₀ (d.s.β/960))
      (lt_min hδ (div_pos s.beta (by norm_num)))
  let a₀ := Gauge.physicalRule W φ m B J b.B hk hd hc
  let a := Gauge.instrument W φ m B J b.B hk hd hc C α
  let v := observe W φ m B J b.B a
  refine ⟨a₀,C,(le_max_left _ _).trans hC,hK,(le_max_left _ _).trans hk',hd',
    hd₀.trans (min_le_left _ _),hr,hr'.trans (min_le_left _ _),⟨θ,ht,hθ,?_⟩,?_,hw⟩
  · obtain ⟨hC₀,h₂₄⟩ := max_le_iff.mp ((le_max_right X _).trans ((le_max_right K₀ _).trans hC))
    filter_upwards [hb',hf,h₀ C hC₀ J,Gauge.base_window φ d.s.β J,
      Gauge.first_columns W φ m g.profiles B J hu,
      Gauge.matrix_covariance_column W φ m g.profiles B J hu] with N h h₁ h₂ h₃ h₄ h₅
    exact h.read h₁ h₂₄ h₂ h₃ h₄ h₅
  have hh : v.c ≤ d.s.β/960 := hr'.trans (min_le_right _ _)
  have hx : X ≤ v.K := (le_max_left _ _).trans ((le_max_right _ _).trans hk')
  have hc' : 4*v.c ≤ d.s.β/240 := by linarith only [hh]
  have hval := Gauge.boundary_values hb hu g hlarge
    (by linarith only [hU]) hG (hsc J) (hg' v)
  filter_upwards [hX (r:=v) hx (by linarith only [hh,hu]) b.B,hg v,hval,ht',
    Gauge.physical_tests (W:=W) (φ:=φ) (m:=m) (B:=B) (J:=J) (R:=b.B) hk hd hc C α,eventually_gt_atTop (0:ℝ)]
    with N hn hg₁ h₁ ht₁ htest hN
  refine hn hg₁ ?_ ht₁ htest
  intro A M L g' v' x hA hM hL hu hx hp
  obtain ⟨hvar,hmat⟩ := h₁ g' v' hA hM hL hu hx hp
  have hfee := Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hc' hN.le))
  exact ⟨hvar.trans hfee,fun i l => (hmat i l).trans hfee⟩

end Critical.Trajectory.Chart
