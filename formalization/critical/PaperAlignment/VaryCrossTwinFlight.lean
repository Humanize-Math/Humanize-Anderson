import PaperAlignment.VaryCrossTwinSection
import Critical.TestedChecks

/-! Carry the extra same-input estimate through the choice of direction
tests, the local estimates and the prepared flight. -/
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

def TwinFlight (B : ℝ) (r : Contact.Rates) : Prop :=
  ∃ᶠ R in atTop, ∀ b : MassBox φ, b.clip = B → b.B = R → 1 ≤ b.M →
    (∀ i, b.time i = Seed.micro (2+1) B i) →
    ∃ᶠ J in atTop, Gauge.BoxControl W φ m B J r ∧
      ∀ f, MeasuredFamily W φ m u B J (r.height φ d.s.β J) b f →
      ∀ K₀ : ℝ, ∀ δ₀ > (0:ℝ), ∃ (a₀ : Rules) (C : ℝ),
        let a := observe W φ m.half B J b.B (observeEnd W φ m B J b.B C α (observeBoth W φ m B J b.B a₀))
        K₀ ≤ C ∧
        184*(1+C)*64 ≤ a.K ∧ K₀ ≤ a.K ∧ a.δ ≤ 1/400 ∧ a.δ ≤ δ₀ ∧ a.c ≤ d.s.β/60 ∧
        let v := observe W φ m B J b.B a
        (∀ᶠ N in atTop, v.Local N) ∧
        (∀ᶠ N in atTop, MovingChecks W φ m B J b.B N v) ∧
        Batch.TwinTests W φ m B J b.B v

variable [StandardBorelSpace Ω] [Nonempty Ω]

variable (G : ℝ → ℝ → DirectionTest)

def TwinRuns (B : ℝ) (hu : d.s.β ≤ 1/100000000) : Prop :=
  ∃ᶠ R in atTop, ∃ᶠ J in atTop, ∀ b : ℕ → ℕ, (∀ i, 0 < b i) →
    ∀ K₀ : ℝ, ∀ δ₀ > (0:ℝ), ∃ (C K δ c : ℝ) (hk : 1280 ≤ K) (hd : 0 < δ) (hc : 0 < c),
      let a := Gauge.wideInstrument W φ m B J R hk hd hc C α
      K₀ ≤ C ∧
      184*(1+C)*64 ≤ a.K ∧ K₀ ≤ a.K ∧ a.δ ≤ 1/400 ∧ a.δ ≤ δ₀ ∧ a.c ≤ d.s.β/240 ∧ a.c ≤ δ₀ ∧
      (∃ f : ℕ, 2 ≤ f ∧ ∃ θ > 0, θ ≤ 1/5000 ∧ ∃ M > 0, ∀ᶠ N in atTop,
        QuietAt (G J R) W φ m B J R N ∧ TestedFlight (G J R) W φ m B J R N C θ M hu f b) ∧
      Batch.TwinTests W φ m B J R ((G J R).limitRule (observe W φ m B J R a))

def TwinLocal (B : ℝ) : Prop :=
  ∃ᶠ R in atTop, ∃ᶠ J in atTop,
    ∀ K₀ : ℝ, ∀ δ₀ > (0:ℝ), ∃ (C K δ c : ℝ) (hk : 1280 ≤ K) (hd : 0 < δ) (hc : 0 < c),
      let a := Gauge.wideInstrument W φ m B J R hk hd hc C α
      K₀ ≤ C ∧
      184*(1+C)*64 ≤ a.K ∧ K₀ ≤ a.K ∧ a.δ ≤ 1/400 ∧ a.δ ≤ δ₀ ∧ a.c ≤ d.s.β/60 ∧ a.c ≤ δ₀ ∧
      (∀ᶠ N in atTop, ((G J R).limitRule (observe W φ m B J R a)).Local N) ∧
      Batch.TwinTests W φ m B J R ((G J R).limitRule (observe W φ m B J R a))

variable {φ W d s m G} {r : Contact.Rates}

theorem TwinRuns.rays {hu : d.s.β ≤ 1/100000000}
    (h : TwinRuns φ W d s m G B hu) (hb : 0 < B) (g : Alarm.Family m)
    (hα : 10*α ≤ Critical.Budget.tau Critical.Budget.a)
    (hclip : Alarm.OffBall.Clipping W φ (Gauge.crudePrice m+2) (B/2))
    (hread : Gauge.Readable W φ m B)
    (hread₁ : Gauge.Readable W φ m.half B)
    (hread₂ : Gauge.Readable W φ m.half.half B)
    (hcov₂ : ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ N in atTop, Gauge.Covered W φ m.half.half B J R N)
    (hgate₂ : ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ N in atTop, GateWindow W φ m.half B J R N)
    (hG : ∀ᶠ N in atTop, Nonempty (Gauge W φ m B N))
    (hcore : ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ N in atTop, Gauge.Core W φ m B J R N)
    (hfield : ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ N in atTop, Gauge.StrongSafe W φ m B J R N)
    (hcov : ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ N in atTop, Gauge.Covered W φ m B J R N)
    (hcov' : ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ N in atTop, Gauge.Covered W φ m.half B J R N)
    (hgate : ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ N in atTop, GateWindow W φ m B J R N)
    (hv : ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ a : Rules, ∀ᶠ N in atTop,
      Gain W φ m B J R (r.height φ d.s.β J) N a) :
    TwinLocal φ W d s m G B := by
  obtain ⟨C₀,h₀⟩ := eventually_atTop.mp (Tangent.Origin.window φ)
  have hstub := Gauge.stub_controls W φ m hb hu hclip hcov' hcov₂ hread hread₁ hread₂
  refine (h.and_eventually (hcore.and (hfield.and (hcov.and
    (hstub.and (hgate.and (hv.and hgate₂))))))).mono ?_
  rintro R ⟨hR,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩
  refine (hR.and_eventually (h₁.and (h₂.and (h₃.and (h₄.and (h₅.and (h₆.and
    (h₇.and (eventually_gt_atTop (0:ℝ)))))))))).mono ?_
  rintro J ⟨hJ,h₁,h₂,h₃,⟨b,hb₀,hb₁⟩,h₅,h₆,h₇,hj⟩ K₀ δ₀ hδ
  obtain ⟨D,_,hD⟩ := Gauge.flight_rates W φ m g.profiles B J hu
  obtain ⟨C,K,δ,c,hk,hd,hc,hC,hK,hk',hd',hd₀,hr,hr',⟨f,hf,θ,ht,hθ,M,hM,hb'⟩,hw⟩ :=
    hJ b hb₀ (max K₀ (max (max C₀ 24) D)) δ₀ hδ
  have hh : c ≤ d.s.β/60 := (show c ≤ d.s.β/240 from hr).trans (by linarith only [s.beta])
  refine ⟨C,K,δ,c,hk,hd,hc,(le_max_left _ _).trans hC,hK,(le_max_left _ _).trans hk',
    hd',hd₀,hh,hr',?_,hw⟩
  let a := Gauge.wideInstrument W φ m B J R hk hd hc C α
  obtain ⟨⟨hC₀,h₂₄⟩,hd₃⟩ := show (C₀ ≤ C ∧ 24 ≤ C) ∧ D ≤ C by
    simpa only [max_le_iff] using ((le_max_right _ _).trans hC)
  have hs := tested_local (G J R) (f:=f) (len:=b) (M:=M) W φ m J R C α g.profiles hu hclip hα
    h₂₄ hj ht hθ hM hk hd hc hK hd' hr (h₀ C hC₀ J) h₂ h₃
  filter_upwards [h₁,h₂,h₃,hb₁ f hf,shared_sites h₅ hG (h₆ a),wide_sites h₅ h₇ hG (h₆ a),
    hs,hb',hD hd₃] with N h₁ h₂ h₃ h₄ hy hw hs htest hrate
  exact hs (h₄ h₃ h₁) hy hw (hrate h₂) htest.1 htest.2

variable {G : ℝ → ℝ → DirectionTest}

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem TwinLocal.prepare (hu : d.s.β ≤ 1/100000000)
    (h : TwinLocal φ W d s m G B) (hb : 0 < B) (g : Alarm.Family m)
    (hpeel : ∀ J : ℝ, ∃ e : Method.TailRange, Method.PeelControl W φ s m 2 B J r e)
    (hsc : ∀ J : ℝ, Spatial.ScarceAt W φ m 2 B J (r.height φ d.s.β J))
    (hG : ∀ᶠ N in atTop, Nonempty (Gauge W φ m B N))
    (hclip : Alarm.OffBall.Clipping W φ (Gauge.crudePrice m+2) (B/2))
    (hcore : ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ N in atTop, Gauge.Core W φ m B J R N)
    (hfield : ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ N in atTop,
      Gauge.StrongSafe W φ m B J R N)
    (hv : ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ a : Rules, ∀ᶠ N in atTop,
      Gain W φ m B J R (r.height φ d.s.β J) N a) :
    TwinFlight φ W u d s m B r := by
  have hdouble : Tendsto (fun R : ℝ => 2*R) atTop atTop :=
    (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop).const_mul_atTop (by norm_num)
  refine (h.and_eventually (hv.and (hfield.and (hcore.and
    ((hdouble.eventually hv).and (eventually_ge_atTop (40:ℝ))))))).mono ?_
  rintro R ⟨hR,hv,hf',ht',hv',hlarge⟩ b hb₁ hb₂ hb₃ hb₄
  rw [← hb₂] at hR hv hf' ht' hv' hlarge
  refine (hR.and_eventually (hv.and (hf'.and (ht'.and (hv'.and
    (large_height φ r s.beta (3*b.B))))))).mono ?_
  rintro J ⟨hJ,hg,hf,ht',hg',hU⟩
  obtain ⟨e,he⟩ := hpeel J
  refine ⟨Gauge.box_control he hb g,?_⟩
  intro f hf' K₀ δ₀ hδ
  obtain ⟨c₁,K₁,hc₁,hsc₁⟩ := Gauge.screen_diff he hb hu g
  obtain ⟨K₂,hshift⟩ := Gauge.shift_order he hb hu g
  obtain ⟨K₃,hrate⟩ := Gauge.shift_rate he hb hu g
  obtain ⟨X,hX⟩ := Gauge.physical_diagonal he hb hu g hclip
  obtain ⟨C,K,δ,c,hk,hd,hc,hC,hK,hk',hd',hd₀,hr,hr',hb',hw⟩ :=
    hJ (max (max K₀ (max K₁ (max K₂ K₃))) X)
      (min δ₀ (min c₁ (d.s.β/960))) (lt_min hδ (lt_min hc₁ (div_pos s.beta (by norm_num))))
  let a₀ := (G J b.B).limitRule (Gauge.physicalRule W φ m B J b.B hk hd hc)
  let a := Gauge.wideInstrument W φ m B J b.B hk hd hc C α
  let v := (G J b.B).limitRule (observe W φ m B J b.B a)
  have heq : v = observe W φ m B J b.B
      (observe W φ m.half B J b.B (observeEnd W φ m B J b.B C α (observeBoth W φ m B J b.B a₀))) := by
    unfold v a Gauge.wideInstrument a₀ observeBoth
    rw [limit_observe,limit_observe,limit_observeEnd,limit_observeWide,limit_observeWide]
  obtain ⟨hk₀,hk₁,hk₂,hk₃⟩ := show K₀ ≤ K ∧ K₁ ≤ K ∧ K₂ ≤ K ∧ K₃ ≤ K by
    simpa only [max_le_iff] using ((le_max_left _ _).trans hk')
  refine ⟨a₀,C,(le_max_left _ _).trans ((le_max_left _ _).trans hC),hK,hk₀,hd',
    hd₀.trans (min_le_left _ _),hr,by rw [← heq]; exact hb',?_,by rw [← heq]; exact hw⟩
  rw [← heq]
  have hh : v.c ≤ d.s.β/960 := (hr'.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hx : X ≤ v.K := (le_max_right _ _).trans hk'
  have hc' : 4*v.c ≤ d.s.β/240 := by linarith only [hh]
  have hval := Gauge.boundary_values hb hu g hlarge
    (by linarith only [hU]) hG (hsc J) (hg' v)
  have hs := hsc₁ (a:=v) hk₁ ((hr'.trans (min_le_right _ _)).trans (min_le_left _ _))
  filter_upwards [hX (r:=v) hx (by linarith only [hh,hu]) b.B,hg v,hval,ht',
    tested_physical (W:=W) (φ:=φ) (m:=m) (B:=B) (J:=J) (R:=b.B) (G J b.B) hk hd hc C α,
    hs,hshift,hrate (r:=v) hk₃,eventually_gt_atTop (0:ℝ)]
    with N hn hg₁ h₁ ht₁ htest hs₁ hs₂ hs₃ hN
  have hval' : Gauge.BoundaryValues W φ m B J b.B N (Real.exp (-(4*v.c*N))) := by
    intro A M L g' v' x hA hM hL hu hx hp
    obtain ⟨hvar,hmat⟩ := h₁ g' v' hA hM hL hu hx hp
    have hfee := Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hc' hN.le))
    exact ⟨hvar.trans hfee,fun i l => (hmat i l).trans hfee⟩
  exact (hn hg₁ hval' ht₁ htest).checks hN (hs₃ hg₁) (hs₁ hg₁ hval') (hs₂ (a:=v) hk₂ hg₁)


end Critical.Trajectory.Chart
