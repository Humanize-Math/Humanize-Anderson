import PaperAlignment.ShapeAlarmColumns
import PaperAlignment.ShapeAlarmReady

/-! From bare retained data to a moving family of anchors. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force
open Function MeasureTheory PAM4D FixedMass ShortTest Filter Method Seed Set
open scoped FixedMass ComplexConjugate InnerProductSpace Classical Topology
open Critical.TwoLoop.Return.FinitePart
open Critical.Shield.Method.PointCut.Look (OnSegment)
local instance instShapeAlarmAlarmEndTapeN1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 890000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {p : Course (Space Ω) m} {n j : ℕ} {x H γ A : ℝ}


theorem segment_spreads (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ) (hm : m.Profiles) :
    ∃ A H γ N₀ : ℝ, 0 ≤ H ∧ 0 < γ ∧ ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0:ℝ) 1), ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s}, v.p.Origin W (segment φ ψ t₀ ht₀) L B → N₀ ≤ v.p.i.length →
      ∀ (r : v.Retained) (j : ℕ), j ≤ r.k →
      ∀ x ∈ Icc (r.logRadius j) (r.logRadius (j+1)), ∀ n ≤ 4,
      Spread (pace γ) (Real.exp x) (tally A H γ n)
        (tensor (I := Fin n) (law P : Measure (Space Ω)) (r.field j x) x) := by
  obtain ⟨H,γ,N₀,hH,hγ,hs⟩ := OffBall.Source.segment_tape_sources (L := L) (B := B) W φ ψ m hm
    (by norm_num : (0:ℝ)<1/16) (1/16)
  let A := max (32*Real.pi) (2*m.separation (segment φ ψ 0 ⟨le_rfl,zero_le_one⟩) L B)
  refine ⟨A,H,γ,N₀,hH,hγ,?_⟩
  intro t₀ ht₀ s v ho hlen r j hj x hx n hn
  obtain ⟨h₁,h₂⟩ := OffBall.Source.interval m r hj hx
  have hj' := (hj.trans r.prior).trans_lt v.inside
  have hp := (pad_tape ho hj' h₁).trans
    (mul_le_mul_of_nonneg_right (le_max_right (32*Real.pi) _) (Real.exp_pos _).le)
  have h₀ : 1/16*(Real.exp x)^2 = radiusTime x/16 := by unfold radiusTime; ring
  have ht : 4*(radiusTime x/16) ≤ 1 := by
    have hu := h₂.trans (v.p.r.unit _ hj')
    unfold radiusTime
    linarith only [hu]
  exact spread_tape (hs ht₀ ho hlen r j hj x hx (peeling x) h₀.le h₀.ge ht)
    (OffBall.Source.field_real r ho hj hx) hj' (le_max_left _ _) hp hH hγ hn

end Critical.Shield.Alarm.Mass.Force
end

noncomputable section
namespace Critical.Shield.Alarm
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Modes Method Readout Mass Set
open scoped FixedMass InnerProductSpace Topology
open Critical.TwoLoop.Return.FinitePart
open Critical.Shield.Method.PointCut.Look (OnSegment)
local instance instShapeAlarmAlarmEndPathsN1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 920000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {b : ℕ → Visit (law P : Measure (Space Ω)) scope}


namespace Visit.Retained

theorem EndpointCosts.segment_eventual (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ) (hmv : MovingProbes m)
    {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ n : ℝ in atTop, ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0:ℝ) 1), ∀ {scope : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) scope} (r : v.Retained),
      v.p.Origin W (segment φ ψ t₀ ht₀) L B → n = v.p.i.length → r.EndpointCosts κ → r.KernelHierarchy κ := by
  obtain ⟨J,hJ⟩ := spatial_cost hκ
  obtain ⟨A,hA⟩ := Force.heat_bound κ
  have ht := Force.allowance_zero.const_mul (A^4*J)
  rw [mul_zero] at ht
  have hw := Real.tendsto_exp_atTop.comp
    (tendsto_id.const_mul_atTop (show 0 < β/2 from half_pos q.setup.beta))
  filter_upwards [ht.eventually (ge_mem_nhds zero_lt_one),
    hw.eventually (eventually_ge_atTop (2*Real.pi))] with n hn hπ
  intro t₀ ht₀ scope v r h he d j hj x hx
  subst n
  exact (d j hj x hx).hierarchy (r.inputs h hj hx) (r.stationary h hmv hj hx)
    (hA (r.small_radii h hπ hj hx).1) hJ hn

end Visit.Retained
end Critical.Shield.Alarm
end

noncomputable section
namespace Critical.Shield.Alarm
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Modes Method Readout Mass Set
open scoped FixedMass InnerProductSpace Topology
open Critical.TwoLoop.Return.FinitePart
open Critical.Shield.Method.PointCut.Look (OnSegment)
local instance instShapeAlarmAlarmEndBottomN1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 920000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {b : ℕ → Visit (law P : Measure (Space Ω)) scope}

namespace Visit.Retained

theorem Bare.segment_eventual (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ) (hmv : MovingProbes m)
    (hm : m.Profiles) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ n : ℝ in atTop, ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0:ℝ) 1), ∀ {scope : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) scope} (r : v.Retained),
      v.p.Origin W (segment φ ψ t₀ ht₀) L B → n = v.p.i.length → r.Bare → r.EndpointCosts κ := by
  obtain ⟨A,H,γ,N₀,hH,hγ,hs⟩ := Force.segment_spreads W φ ψ m L B hm
  let M := Force.tally A H γ
  have hk := Force.pace_pos hγ
  obtain ⟨J,hJ⟩ := spatial_cost (div_pos hk (by norm_num : (0:ℝ)<16))
  obtain ⟨U,hU⟩ := spatial_cost hk
  obtain ⟨D,hD⟩ := Force.heat_bound (Force.pace γ)
  refine ⟨(Force.pace γ/1024)/97,by positivity,?_⟩
  filter_upwards [Force.margins (Force.coarse M D U J),eventually_ge_atTop N₀,
    eventually_ge_atTop 1] with n he hn hn'
  intro t₀ ht₀ scope v r h heq d j hj x hx
  subst n
  have h₀ := OffBall.Source.interval m r hj hx
  have hw := h₀.2.trans (v.p.r.unit _ ((hj.trans r.prior).trans_lt v.inside))
  have hu : Real.exp x ≤ 1 := by nlinarith
  have hi := r.inputs h hj hx
  have hr := (d j hj x hx).rough hi hn' (r.stationary h hmv hj hx)
    (hD hu) hU hJ (Force.tally_nonneg hH A γ) (hs ht₀ h hn r j hj x hx)
  exact (d j hj x hx).costs hi hr hn' he

end Visit.Retained
end Critical.Shield.Alarm
end

noncomputable section
namespace Critical.Shield.Alarm
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Modes Method Readout Mass Set
open Critical.Shield.Method.PointCut.Look (OnSegment)
open scoped FixedMass InnerProductSpace Topology
local instance instShapeAlarmBareOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 920000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier} {χ : ℕ → UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {b : ℕ → Visit (law P : Measure (Space Ω)) scope}

theorem VaryAnchors.of_transport {step : ∀ n, (b n).Retained}
    (hl : Tendsto (length b) atTop atTop) (A : ℝ)
    {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0)) (hc : ∀ᶠ n in atTop,
      (∃ c, (b n).p.Born W (χ n) L B c ∧ |c-1| * (b n).p.i.ε^2 * Real.sqrt (length b n) ≤ A) ∧
      (step n).Transported (e n)) : VaryAnchors W χ L B step := by
  have hv := he.const_mul 10
  rw [mul_zero] at hv
  refine ⟨A,_,hv,?_⟩
  filter_upwards [hc,hl.eventually (eventually_ge_atTop 1),
    he.eventually (ge_mem_nhds zero_lt_one)] with n hn hr hu
  obtain ⟨c,hc,_⟩ := hn.1
  exact ⟨hn.1,hn.2.anchored hc.origin hr hu⟩


theorem VaryAnchors.of_local {step : ∀ n, (b n).Retained}
    (hl : Tendsto (length b) atTop atTop) (A : ℝ)
    {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0)) (hc : ∀ᶠ n in atTop,
      (∃ c, (b n).p.Born W (χ n) L B c ∧ |c-1| * (b n).p.i.ε^2 * Real.sqrt (length b n) ≤ A) ∧
      (step n).LocalMoments (e n)) : VaryAnchors W χ L B step := by
  have hv := he.const_mul 15368
  rw [mul_zero] at hv
  refine VaryAnchors.of_transport hl A hv ?_
  filter_upwards [hc] with n hn
  obtain ⟨c,hc,_⟩ := hn.1
  exact ⟨hn.1,hn.2.transported hc.origin⟩


structure VaryColumns (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (χ : ℕ → UnitTorusMollifier) (L B : ℝ) (step : ∀ n, (b n).Retained) : Prop where
  smooth : ∃ (A : ℝ) (e : ℕ → ℝ), Tendsto e atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
    (∃ c, (b n).p.Born W (χ n) L B c ∧ |c-1| * (b n).p.i.ε^2 * Real.sqrt (length b n) ≤ A) ∧
    (step n).SmoothMoments (e n)

theorem VaryColumns.anchors {step : ∀ n, (b n).Retained}
    (d : VaryColumns W χ L B step) (hχ : OnSegment χ φ ψ) (hmv : MovingProbes m)
    (hl : Tendsto (length b) atTop atTop) (r : Reference b) : VaryAnchors W χ L B step := by
  obtain ⟨A,e,he,hc⟩ := d.smooth
  obtain ⟨R,_,hs⟩ := Visit.Retained.segment_seeds_window W φ ψ m L B A hmv
  have hj := Visit.Retained.segment_column_window W φ ψ m L B hmv
  let H (n : ℕ) := max (e n) (max (R/fourthRoot (length b n)) (1/length b n))
  have h₀ : Tendsto (fun n => R/fourthRoot (length b n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (fourthRoot_top.comp hl)
  have h₁ : Tendsto (fun n => 1/length b n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hl
  have hH : Tendsto H atTop (𝓝 0) := by
    simpa only [H,max_self] using he.max (h₀.max h₁)
  have h₂ : Tendsto (fun n => coefficient (r.G n)) atTop (𝓝 (2*Real.pi^2)) := by
    have ht : Continuous (fun g : KineticMatrix => Real.sqrt g.det) :=
      Real.continuous_sqrt.comp (continuous_id.matrix_det)
    simpa only [coefficient,Matrix.det_one,Real.sqrt_one,Function.comp_def,mul_one] using
      (((ht.tendsto _).comp r.near).const_mul (2*Real.pi^2))
  refine VaryAnchors.of_local hl A hH ?_
  filter_upwards [hc,hl.eventually hs,hl.eventually hj,hl.eventually (eventually_ge_atTop (1:ℝ)),
    hH.eventually (ge_mem_nhds zero_lt_one),
    h₂.eventually (gt_mem_nhds (by nlinarith only [Real.two_le_pi] :
      2*Real.pi^2 < 3*Real.pi^2))] with n hn h₃ h₄ hl' hu ht
  obtain ⟨c,hb,hm⟩ := hn.1
  have hi := Visit.Retained.strength_bound hb.origin ht.le (r.clock n)
  have hd : (step n).SmoothMoments (H n) := hn.2.mono (le_max_left _ _)
  have hu' : 1/length b n ≤ H n := le_max_of_le_right (le_max_right _ _)
  have hv : R/fourthRoot (length b n) ≤ H n := le_max_of_le_right (le_max_left _ _)
  obtain ⟨t₀,ht₀,heq⟩ := hχ n
  rw [heq] at hb
  exact ⟨hn.1,hd.localize hl' hu hu' hv
    (h₃ ht₀ (step n) hb.origin hb rfl hi hm) (h₄ ht₀ (step n) hb.origin rfl)⟩


structure VaryColumnSources (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (χ : ℕ → UnitTorusMollifier) (L B : ℝ) (step : ∀ n, (b n).Retained) : Prop where
  smooth : ∃ (A κ : ℝ) (e : ℕ → ℝ), 0 < κ ∧ Tendsto e atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
    (∃ c, (b n).p.Born W (χ n) L B c ∧ |c-1| * (b n).p.i.ε^2 * Real.sqrt (length b n) ≤ A) ∧
    (step n).SourceControl (e n) κ

theorem VaryColumnSources.columns {step : ∀ n, (b n).Retained}
    (d : VaryColumnSources W χ L B step) (hl : Tendsto (length b) atTop atTop) :
    VaryColumns W χ L B step := by
  obtain ⟨A,κ,e,hκ,he,hs⟩ := d.smooth
  obtain ⟨C,hC⟩ := spatial_cost hκ
  obtain ⟨J,hJ,hj⟩ := localized_diagonal
  have ht := he.const_mul (1+(14+J)*C)
  rw [mul_zero] at ht
  refine ⟨A,_,ht,?_⟩
  filter_upwards [hs,hl.eventually (eventually_ge_atTop (1:ℝ)),he.eventually (ge_mem_nhds zero_lt_one)]
    with n hn h₁ h₂
  obtain ⟨c,hc,_⟩ := hn.1
  exact ⟨hn.1,hn.2.moments hC hJ hj hc.origin h₁ h₂⟩


structure VaryPointSources (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (χ : ℕ → UnitTorusMollifier) (L B : ℝ) (step : ∀ n, (b n).Retained) : Prop where
  smooth : ∃ (A κ : ℝ) (e : ℕ → ℝ), 0 < κ ∧ Tendsto e atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
    (∃ c, (b n).p.Born W (χ n) L B c ∧ |c-1| * (b n).p.i.ε^2 * Real.sqrt (length b n) ≤ A) ∧
    (step n).PointControl (e n) κ

theorem VaryPointSources.anchors {step : ∀ n, (b n).Retained}
    (d : VaryPointSources W χ L B step) (hχ : OnSegment χ φ ψ) (hmv : MovingProbes m)
    (hl : Tendsto (length b) atTop atTop) (r : Reference b) : VaryAnchors W χ L B step := by
  obtain ⟨A,κ,e,hκ,he,hs⟩ := d.smooth
  obtain ⟨J,γ,hd,hγ,hk⟩ := OffBall.Gaussian.kernel_bound
  let δ := min κ (γ/3)
  have hδ : 0 < δ := lt_min hκ (by positivity)
  have hg : 3*δ ≤ γ := by linarith only [show δ ≤ γ/3 from min_le_right _ _]
  obtain ⟨C,hC⟩ := spatial_cost hδ
  have ht := he.const_mul (1+3*J*C^2)
  rw [mul_zero] at ht
  have hw := Real.tendsto_exp_atTop.comp (hl.const_mul_atTop (half_pos q.setup.beta))
  refine VaryColumns.anchors (VaryColumnSources.columns ?_ hl) hχ hmv hl r
  refine ⟨A,δ,_,hδ,ht,?_⟩
  filter_upwards [hs,hw.eventually (eventually_ge_atTop (2*Real.pi))] with n hn hπ
  obtain ⟨c,hc,_⟩ := hn.1
  exact ⟨hn.1,hn.2.source hc.origin hmv hπ hC (min_le_left _ _) hg hd hk⟩


structure VaryAritySources (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (χ : ℕ → UnitTorusMollifier) (L B : ℝ) (step : ∀ n, (b n).Retained) : Prop where
  smooth : ∃ A κ : ℝ, 0 < κ ∧ ∀ᶠ n in atTop,
    (∃ c, (b n).p.Born W (χ n) L B c ∧ |c-1| * (b n).p.i.ε^2 * Real.sqrt (length b n) ≤ A) ∧
    (step n).KernelHierarchy κ

theorem VaryAritySources.anchors {step : ∀ n, (b n).Retained}
    (d : VaryAritySources W χ L B step) (hχ : OnSegment χ φ ψ) (hmv : MovingProbes m)
    (hl : Tendsto (length b) atTop atTop) (r : Reference b) : VaryAnchors W χ L B step := by
  obtain ⟨A,κ,hκ,hs⟩ := d.smooth
  have ht := (Force.small_tendsto.comp hl).const_mul 10
  rw [mul_zero] at ht
  refine VaryPointSources.anchors ?_ hχ hmv hl r
  refine ⟨A,κ,_,hκ,ht,?_⟩
  filter_upwards [hs,hl.eventually (eventually_ge_atTop (1:ℝ))] with n hn h₁
  obtain ⟨c,hc,_⟩ := hn.1
  exact ⟨hn.1,hn.2.points hc.origin hmv h₁ hκ⟩


structure VaryEndpointSources (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (χ : ℕ → UnitTorusMollifier) (L B : ℝ) (step : ∀ n, (b n).Retained) : Prop where
  smooth : ∃ A κ : ℝ, 0 < κ ∧ ∀ᶠ n in atTop,
    (∃ c, (b n).p.Born W (χ n) L B c ∧ |c-1| * (b n).p.i.ε^2 * Real.sqrt (length b n) ≤ A) ∧
    (step n).EndpointCosts κ

theorem VaryEndpointSources.anchors {step : ∀ n, (b n).Retained}
    (d : VaryEndpointSources W χ L B step) (hχ : OnSegment χ φ ψ) (hmv : MovingProbes m)
    (hl : Tendsto (length b) atTop atTop) (r : Reference b) : VaryAnchors W χ L B step := by
  obtain ⟨A,κ,hκ,hs⟩ := d.smooth
  refine VaryAritySources.anchors ?_ hχ hmv hl r
  refine ⟨A,κ,hκ,?_⟩
  filter_upwards [hs,hl.eventually (Visit.Retained.EndpointCosts.segment_eventual W φ ψ m L B hmv hκ)]
    with n hn h₁
  obtain ⟨c,hc,_⟩ := hn.1
  obtain ⟨t₀,ht₀,heq⟩ := hχ n
  rw [heq] at hc
  exact ⟨hn.1,h₁ ht₀ _ hc.origin rfl hn.2⟩


structure VaryBareSources (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (χ : ℕ → UnitTorusMollifier) (L B : ℝ) (step : ∀ n, (b n).Retained) : Prop where
  smooth : ∃ A : ℝ, ∀ᶠ n in atTop,
    (∃ c, (b n).p.Born W (χ n) L B c ∧ |c-1| * (b n).p.i.ε^2 * Real.sqrt (length b n) ≤ A) ∧
    (step n).Bare

theorem VaryBareSources.anchors {step : ∀ n, (b n).Retained}
    (d : VaryBareSources W χ L B step) (hχ : OnSegment χ φ ψ) (hm : m.Profiles) (hmv : MovingProbes m)
    (hl : Tendsto (length b) atTop atTop) (r : Reference b) : VaryAnchors W χ L B step := by
  obtain ⟨A,hs⟩ := d.smooth
  obtain ⟨κ,hκ,he⟩ := Visit.Retained.Bare.segment_eventual W φ ψ m L B hmv hm
  refine VaryEndpointSources.anchors ?_ hχ hmv hl r
  refine ⟨A,κ,hκ,?_⟩
  filter_upwards [hs,hl.eventually he] with n hn h₁
  obtain ⟨c,hc,_⟩ := hn.1
  obtain ⟨t₀,ht₀,heq⟩ := hχ n
  rw [heq] at hc
  exact ⟨hn.1,h₁ ht₀ _ hc.origin rfl hn.2⟩


end Critical.Shield.Alarm
end
