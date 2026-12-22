import Critical.TestedRuns
import Critical.FlightChecks
import Critical.TimedFlight
import Critical.StillChecks

noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

  (u : ℝ) {α ρ B : ℝ} (d : LocalPlan (α/2))
  (s : Seed.Plan d.s.β) (m : Method s.setup)

open Method.MeanPath Method.Vary


variable {φ W u d s m} {r : Contact.Rates}

theorem limit_observe {β : ℝ} {q : Seed.Plan β} {m : Method q.setup} {J R : ℝ} (G : DirectionTest) (a : Rules) :
    G.limitRule (observe W φ m B J R a) = observe W φ m B J R (G.limitRule a) := by
  unfold DirectionTest.limitRule observe
  dsimp only
  congr 1
  funext N n
  unfold Views
  dsimp only
  congr 1 <;> funext i <;> cases i <;> rfl

theorem limit_observeWide {β : ℝ} {q : Seed.Plan β} {m : Method q.setup} {J R : ℝ} (G : DirectionTest) (a : Rules) :
    G.limitRule (observeWide W φ m B J R a) = observeWide W φ m B J R (G.limitRule a) := by
  unfold DirectionTest.limitRule observeWide
  dsimp only
  congr 1
  funext N n
  unfold WideViews
  dsimp only
  congr 1 <;> funext i <;> cases i <;> rfl

theorem limit_observeEnd {β : ℝ} {q : Seed.Plan β} {m : Method q.setup} {J R C : ℝ} (G : DirectionTest) (a : Rules) :
    G.limitRule (observeEnd W φ m B J R C α a) = observeEnd W φ m B J R C α (G.limitRule a) := by
  unfold DirectionTest.limitRule observeEnd
  dsimp only
  congr 1
  funext N n
  unfold EndSensors
  dsimp only
  congr 1 <;> funext i <;> cases i <;> rfl

open Method.Vary.Gauge in
theorem tested_physical {J R K δ c : ℝ} (G : DirectionTest)
    (hk : 1280 ≤ K) (hd : 0 < δ) (hc : 0 < c) (C α : ℝ) :
    ∀ᶠ N in atTop, PhysicalTests W φ m B J R N
      (G.limitRule (observe W φ m B J R (wideInstrument W φ m B J R hk hd hc C α))) := by
  filter_upwards [wide_physical_tests (W:=W) (φ:=φ) (m:=m) (B:=B) (J:=J) (R:=R) hk hd hc C α]
    with N ht
  refine ⟨ht.1,?_⟩
  intro n L A g w hn hl ha ht' hs p hh a hv hu
  exact ht.2 g hn hl ha ht' hs p hh a ((G.good _).mp hv).1 hu

variable {G : ℝ → ℝ → DirectionTest}

theorem LocalTested.prepare (hu : d.s.β ≤ 1/100000000)
    (h : LocalTested φ W d s m G B) (hb : 0 < B) (g : Alarm.Family m)
    (hpeel : ∀ J : ℝ, ∃ e : Method.TailRange, Method.PeelControl W φ s m 2 B J r e)
    (hsc : ∀ J : ℝ, Spatial.ScarceAt W φ m 2 B J (r.height φ d.s.β J))
    (hG : ∀ᶠ N in atTop, Nonempty (Gauge W φ m B N))
    (hclip : Alarm.OffBall.Clipping W φ (Gauge.crudePrice m+2) (B/2))
    (hcore : ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ N in atTop, Gauge.Core W φ m B J R N)
    (hfield : ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ N in atTop,
      Gauge.StrongSafe W φ m B J R N)
    (hv : ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ a : Rules, ∀ᶠ N in atTop,
      Gain W φ m B J R (r.height φ d.s.β J) N a) :
    PreparedFlight φ W u d s m B r := by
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
