import Critical.MeterBoundaryProof
import Critical.LensMovingRuns
import Critical.DiagonalRuns

/-! The integer change of mesh is controlled using the physical gains and the scarce-event estimate. -/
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


def GridRuns (B : ℝ) (r : Contact.Rates) (hu : d.s.β ≤ 1/100000000) : Prop :=
  ∃ᶠ R in atTop, ∀ b : MassBox φ, b.clip = B → b.B = R → 1 ≤ b.M →
    (∀ i, b.time i = Seed.micro (2+1) B i) →
    ∃ᶠ J in atTop, ∀ f, MeasuredFamily W φ m u B J (r.height φ d.s.β J) b f →
      ∀ K₀ : ℝ, ∀ δ₀ > (0:ℝ), ∃ (a₀ : Rules) (C : ℝ),
        let a := observe W φ m.half B J b.B (observeTests W φ m B J b.B C α a₀)
        K₀ ≤ C ∧
        184*(1+C)*64 ≤ a.K ∧ K₀ ≤ a.K ∧ a.δ ≤ 1/400 ∧ a.δ ≤ δ₀ ∧ a.c ≤ d.s.β/60 ∧ a.c ≤ δ₀ ∧
        (∃ θ > 0, θ ≤ 1/5000 ∧ ∀ᶠ N in atTop, ReadSampledTests W φ m B J b.B N C θ a hu) ∧
        let v := observe W φ m B J b.B a
        (∀ᶠ N in atTop, DiagonalTests W φ m B J b.B N v) ∧
        ∃ᶠ k in atTop, ∀ w : Batch W φ m B v k,
          let p := w.canonical
          let A := r.height φ d.s.β J
          p.Reached u J A f → (∀ v, p.Mounted v u J A f) →
          p.SignalTests u J A f →
          ∃ z : Batch.Transit, 8*v.accumulated ≤ z.D ∧ p.SegmentTests f A z r u J

variable {φ W u d s m} {r : Contact.Rates}

theorem GridRuns.moving {hu : d.s.β ≤ 1/100000000}
    (h : GridRuns φ W u d s m B r hu) (hb : 0 < B) (g : Alarm.Family m)
    (hpeel : ∀ J : ℝ, ∃ e : Method.TailRange, Method.PeelControl W φ s m 2 B J r e)
    (hsc : ∀ J : ℝ, Spatial.ScarceAt W φ m 2 B J (r.height φ d.s.β J))
    (hG : ∀ᶠ N in atTop, Nonempty (Gauge W φ m B N))
    (hfield : ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ N in atTop,
      Gauge.JetSafe W φ m B J R N)
    (hv : ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ a : Rules, ∀ᶠ N in atTop,
      Gain W φ m B J R (r.height φ d.s.β J) N a) :
    LensMovingRuns φ W u d s m B r hu := by
  have hdouble : Tendsto (fun R : ℝ => 2*R) atTop atTop :=
    (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop).const_mul_atTop (by norm_num)
  refine (h.and_eventually (hv.and (hfield.and
    ((hdouble.eventually hv).and (eventually_ge_atTop (40:ℝ)))))).mono ?_
  rintro R ⟨hR,hv,hf',hv',hlarge⟩ b hb₁ hb₂ hb₃ hb₄
  rw [← hb₂] at hv hf' hv' hlarge
  refine ((hR b hb₁ hb₂ hb₃ hb₄).and_eventually (hv.and (hf'.and (hv'.and
    (large_height φ r s.beta (3*b.B)))))).mono ?_
  rintro J ⟨hJ,hg,hf',hg',hU⟩
  let c := d.s.β/240
  have hc : 0 < c := div_pos s.beta (by norm_num)
  obtain ⟨e,he⟩ := hpeel J
  refine ⟨Gauge.box_control he hb g,?_⟩
  intro f hf K₀ δ₀ hδ
  obtain ⟨c₁,K₁,hc₁,hs⟩ := Gauge.screen_diff he hb hu g
  obtain ⟨K₂,hshift⟩ := Gauge.shift_order he hb hu g
  obtain ⟨K₃,hrate⟩ := Gauge.shift_rate he hb hu g
  let δ := min δ₀ (min c₁ (c/4))
  obtain ⟨a₀,C,hC,hK,hk,hd,hd',hr,hr',⟨θ,ht,hθ,hb'⟩,hm,hw⟩ :=
    hJ f hf (max K₀ (max K₁ (max K₂ K₃))) δ (by unfold δ; positivity)
  let a := observe W φ m.half B J b.B (observeTests W φ m B J b.B C α a₀)
  let v := observe W φ m B J b.B a
  refine ⟨a₀,C,(le_max_left _ _).trans hC,hK,(le_max_left _ _).trans hk,hd,
    hd'.trans (min_le_left _ _),hr,⟨θ,ht,hθ,?_⟩,?_,hw⟩
  · filter_upwards [hb',hf',Gauge.read_cost W φ m g.profiles B J hu] with N h₁ h₂ h₃
    exact h₁.jet h₂ h₃
  obtain ⟨hk₁,hk'⟩ := max_le_iff.mp ((le_max_right _ _).trans hk)
  obtain ⟨hk₂,hk₃⟩ := max_le_iff.mp hk'
  have hh : v.c ≤ min c₁ (c/4) := hr'.trans (min_le_right _ _)
  have hc' : 4*v.c ≤ c := by linarith only [hh.trans (min_le_right _ _)]
  have hval := Gauge.boundary_values hb hu g hlarge
    (by linarith only [hU]) hG (hsc J) (hg' v)
  have hs' := hs (a:=v) hk₁ (hh.trans (min_le_left _ _))
  filter_upwards [hm,hval,hs',hg v,hshift,hrate (r:=v) hk₃,eventually_gt_atTop (0:ℝ)] with N hm h₀ h₁ h₂ h₃ h₄ hn
  refine hm.checks hn (h₄ h₂) (h₁ h₂ ?_) (h₃ (a:=v) hk₂ h₂)
  intro A M L g' v' x hA hM hL hu hx hp
  obtain ⟨hvar,hmat⟩ := h₀ g' v' hA hM hL hu hx hp
  have hfee := Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hc' hn.le))
  exact ⟨hvar.trans hfee,fun i l => (hmat i l).trans hfee⟩

end Critical.Trajectory.Chart
