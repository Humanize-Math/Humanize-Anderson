import Critical.ShortCubicProof
import Critical.ShortRunChart

/-! A local version of the short-test estimates. We only need the
dyadic records at which the modified Gaussian test is made. Neither
the identity matrix at the unrounded terminal time nor comparison of
two distinct trajectories enters this argument. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Filter Topology Modes Readout Shield Shield.Method ShortTest
open scoped FixedMass
local instance endpointShortFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 900000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (u : ℝ) (d : LocalPlan (q.rate/2)) (B : ℝ) (s : Seed.Plan d.s.β) (m : Method s.setup)
  (mesh : q.RadialChoice d B s)




def OnDyadic (J A : ℝ) : Prop :=
  ∀ᶠ j in atTop, ∀ (i : Cutoff) (a : ℝ),
    let p := q.Mark i a j
    RunsIn W φ (Half.Domain W φ m q.L B J A) (q.L+1) B (scale j) p.i p.c
      (p.i.y*Real.sqrt p.G.det/scale j - 1) (matrixCube_of_upper p.symm p.cube)

variable {q φ W u B s m d mesh}

theorem CubicSpatial.automatic_dyadic {J A H : ℝ} {r : FirstContact.Contact.Rates} {e : TailRange}
    (hd : d.s.β ≤ 10*s.δ) (hB : 0 < B) (g : Alarm.Family m)
    (hu : SurveyRange W φ m q.L B J (Half.Domain W φ m q.L B J A) r e)
    (hh : SurveyBounds W φ m (q.L+1) B (Half.Domain W φ m q.L B J A) H)
    (hs : q.OnDyadic φ W d B s m J A) :
    q.CubicSpatial φ W u d B s m mesh := by
  intro i a x hi hx
  let t := 64*d.s.β
  have ht := d.positive
  have ht' : 50*d.s.β < t := by unfold t; linarith only [ht]
  have hb := d.stopping
  unfold Critical.Budget.tau at hb
  have h₁ : 18*t < (q.rate/2)/2 := by
    unfold t; linarith only [hb,d.s.margin,ht,d.s.positive]
  have h₂ : t < 1 := by unfold t; linarith only [hb,d.upper]
  have h₃ : d.s.β < t := by linarith only [ht,ht']
  obtain ⟨K,hK,hm⟩ := hu.third hh hB g h₃ h₂
  refine ⟨t,K,1/2,ht.trans h₃,hK,by norm_num,h₁,h₂,ht',?_⟩
  unfold OnDyadic at hs
  filter_upwards [hs,scale_tendsto.eventually hm] with j hj hq
  apply Filter.Eventually.of_forall
  intro n
  intro hg p hf _ _
  let s₀ := mesh j p.i hf.layers.1.grid_exists
  have hd' := hj (i n) (a n) hf.layers.1.good.2.1.1 s₀
  let b := shortCourse W φ d s m p hf s₀
  have he : b.i.length = scale j := p.size.length
  have hz : b.a = HeatVectors.a (q.testPoint (i n) (a n) j) := rfl
  intro k hk
  exact hq b he he hd' (hd'.admissible he hd) _ hz k hk.1 hk.2.1 hk.2.2

theorem CubicSpatial.masses_dyadic {J A H : ℝ} {r : FirstContact.Contact.Rates} {e : TailRange}
    (h : q.CubicSpatial φ W u d B s m mesh)
    (hd : d.s.β ≤ 10*s.δ)
    (hB : 0 < B) (hprof : m.Profiles)
    (hu : SurveyRange W φ m q.L B J (Half.Domain W φ m q.L B J A) r e)
    (hh : SurveyBounds W φ m (q.L+1) B (Half.Domain W φ m q.L B J A) H)
    (hs : q.OnDyadic φ W d B s m J A) :
    q.MassSpatial φ W u d B s m mesh := by
  intro i a x hi hx
  obtain ⟨t,K,ρ,ht,hK,hρ,h₁,h₂,h₃,hm⟩ := h i a x hi hx
  have hb := hu.cubic_masses hh hd hB hprof (by linarith only [s.beta,h₃] : d.s.β < t)
  refine ⟨t,K,ρ,ht,zero_le_one.trans hK,hρ,h₁,h₂,h₃,?_⟩
  unfold OnDyadic at hs
  filter_upwards [hs,hb,hm] with j hj hq hn
  filter_upwards [hn] with n hn
  intro hg p hf hv hb hpar
  let s₀ := mesh j p.i hf.layers.1.grid_exists
  have hd' := hj (i n) (a n) hf.layers.1.good.2.1.1 s₀
  exact hq p hf hv hb s₀ hpar hd' hK _ _ (hn hg hf hv hb)

variable [StandardBorelSpace Ω] [Nonempty Ω]

theorem MassSpatial.anchor_dyadic {J A H : ℝ} {r : FirstContact.Contact.Rates} {e : TailRange}
    (h : q.MassSpatial φ W u d B s m mesh)
    (hd : d.s.β ≤ 10*s.δ)
    (hmove : Alarm.MovingProbes m)
    (hu : SurveyRange W φ m q.L B J (Half.Domain W φ m q.L B J A) r e)
    (hh : SurveyBounds W φ m (q.L+1) B (Half.Domain W φ m q.L B J A) H)
    (hs : q.OnDyadic φ W d B s m J A) :
    q.AnchorSpatial φ W u d B s m mesh := by
  intro i a x hi hx
  obtain ⟨C,hb⟩ := hu.anchor_masses (d := d) hmove hh hd
  obtain ⟨t,K,ρ,ht,hK,hρ,h₁,h₂,h₃,hm⟩ := h i a x hi hx
  refine ⟨t,C K,ρ,ht,hρ,h₁,h₂,h₃,?_⟩
  have ht' : Tendsto (fun j => Real.exp (-t*scale j)) atTop (𝓝 0) := by
    simp only [neg_mul]
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (scale_tendsto.const_mul_atTop ht)
  have he (c : ℝ) : ∀ᶠ j in atTop, c*Real.exp (-t*scale j) ≤ 1 :=
    (show Tendsto (fun j => c*Real.exp (-t*scale j)) atTop (𝓝 0) by
      simpa only [mul_zero] using ht'.const_mul c).eventually (ge_mem_nhds zero_lt_one)
  unfold OnDyadic at hs
  filter_upwards [hs,hb,hm,he 2,he (4*Real.pi)] with j hj hq hn h2 hπ
  filter_upwards [hn] with n hn
  intro hg p hf hv hb hpar
  let s₀ := mesh j p.i hf.layers.1.grid_exists
  have hu := hj (i n) (a n) hf.layers.1.good.2.1.1 s₀
  exact hq p hf hv hb s₀ hpar hu hK hρ h2 hπ _ _ (hn hg hf hv hb hpar)

theorem AnchorSpatial.paired_dyadic {J J' A A' H : ℝ} (h : q.AnchorSpatial φ W u d B s m mesh)
    (hd : d.s.β ≤ 10*s.δ)
    (hc : Spatial.ScarceAt W φ m q.L B J' A')
    (hh : SurveyBounds W φ m (q.L+1) B (Half.Domain W φ m q.L B J A) H)
    (hj : J ≤ J') (ha' : A ≤ A')
    (hs : q.OnDyadic φ W d B s m J A) :
    q.PairedSpatial φ W u d B s m mesh := by
  intro i a x hi hx
  obtain ⟨K₁,_,hb⟩ := anchor_checks hc hh hj ha' hd
  obtain ⟨t,K,ρ,ht,hρ,h₁,h₂,h₃,hm⟩ := h i a x hi hx
  refine ⟨t,max K K₁,ρ,ht,hρ,h₁,h₂,h₃,?_⟩
  unfold OnDyadic at hs
  filter_upwards [hs,hb,hm] with j hj hq hn
  filter_upwards [hn] with n hn
  intro hg p hf hv hb hpar
  let s₀ := mesh j p.i hf.layers.1.grid_exists
  have hu := hj (i n) (a n) hf.layers.1.good.2.1.1 s₀
  have hw : Real.exp (-scale j) ≤ Real.exp (-t*scale j) :=
    Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right h₂.le (scale_pos j).le])
  exact hq p hf hv hb s₀ hpar hu _ _ _ hw (le_max_left _ _) (le_max_right _ _)
    (hn hg hf hv hb hpar)

theorem CoreSpatial.spatial_dyadic {J : ℝ} (h : q.CoreSpatial φ W u d B s m mesh)
    (hd : d.s.β ≤ 10*s.δ)
    {A H : ℝ} {r : FirstContact.Contact.Rates} {e : TailRange}
    (hu : SurveyRange W φ m q.L B J (Half.Domain W φ m q.L B J A) r e)
    (hb : SurveyBounds W φ m (q.L+1) B (Half.Domain W φ m q.L B J A) H)
    (hs : q.OnDyadic φ W d B s m J A) :
    q.SpatialTests φ W u d B s m mesh := by
  intro i a x hi hx
  obtain ⟨K₀,c₀,hc₀,hr⟩ := hu.reduce_short hb hd
  obtain ⟨t,K,ρ,c,ht,hK,hρ,hc,hk,hC,h₁,h₂,h₃,h₄,hm⟩ := h i a x hi hx K₀ c₀ hc₀
  refine ⟨t,ShortAt.coreScale hK hρ hc,ht,h₁,h₂,h₃,h₄,?_⟩
  have hw : Tendsto (fun j => Real.exp (-t*scale j)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (scale_tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr ht))
  have small (M : ℝ) : ∀ᶠ j in atTop, M*Real.exp (-t*scale j) ≤ 1 :=
    (hw.const_mul M).eventually (ge_mem_nhds (by rw [mul_zero]; exact zero_lt_one))
  unfold OnDyadic at hs
  filter_upwards [hs,hr,hm,small 2,small (4*Real.pi)] with j hj hq hn h₂' hπ
  filter_upwards [hn] with n hn
  intro hg p hf hv hb hpar
  let s₀ := mesh j p.i hf.layers.1.grid_exists
  have hu := hj (i n) (a n) hf.layers.1.good.2.1.1 s₀
  exact hq p hf hv hb s₀ hpar hu hK hρ hc hk hC h₂' hπ _ _ (hn hg hf hv hb hpar)

end Critical.Trajectory.Chart
