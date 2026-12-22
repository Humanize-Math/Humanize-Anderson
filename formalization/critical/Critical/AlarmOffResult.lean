import Critical.AlarmOffAssembly

/-! Continuation, comparison and the short observation use a single
physical chart. The estimates on the open mass intervals use the
same induction as the samples at the endpoints. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Filter Readout Shield Shield.Method Modes Set
open scoped FixedMass InnerProductSpace Interval Topology
local instance alarmOffResultInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 530000
set_option synthInstance.maxHeartbeats 95000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (d : LocalPlan (q.rate/2)) (B : ℝ) (s : Seed.Plan d.s.β) (m : Method s.setup)
  (mesh : q.RadialChoice d B s)
  (align : ℕ → Record.Box → Record.Box → ℝ) (u : ℝ)
  (scope : Alarm.Course (Space Ω) m → Prop)


namespace SurveyTests
variable {q φ W d B s m mesh align u}
  (h : q.SurveyTests φ W d B s m mesh align u)

include h
theorem track (hB : 0 < B) :
    q.TrackData φ W d B s m mesh align u := by
  refine ⟨h.size,h.rate,h.small,h.massRate,h.power,h.upper,h.shooting,h.last,?_⟩
  obtain ⟨_,_,test⟩ := h.surveyed hB
  intro R hR
  obtain ⟨scope,hd,⟨C,a,J,hC,hJ,steps⟩,_⟩ := test R hR
  obtain ⟨T,ht⟩ := hd.uniform
  have hu : q.UniformAlarms φ W d B s m scope T := by
    intro N i c x G hG hl hv
    exact (ht _ _ _ _ _ hl hv).1
  refine ⟨C,a,J,hC,hJ,?_⟩
  filter_upwards [steps,scale_tendsto.eventually (eventually_ge_atTop T)] with j hj htop
  filter_upwards [hj] with i hi
  intro hready b hb x hx
  obtain ⟨hf,hs⟩ := hi hready b hb hx
  refine ⟨hf,?_⟩
  intro l hjl hli hl hv
  obtain ⟨h₁,h₂,h₃⟩ := hs l hjl hli hl hv
  exact ⟨h₁,h₂.samples hu (htop.trans (scale_mono hjl)) hli,h₃⟩

theorem continuation (hB : 0 < B) :
    q.Continuation φ (Seed.copy W 0) u :=
  (h.track hB).continuation hB h.profiles h.basis.normalized h.single

theorem alarms :
    q.Alarms φ W u B s m := by
  obtain ⟨_,_,test⟩ := h.tests
  refine ⟨h.basis,?_,?_⟩
  · intro R hR
    obtain ⟨scope,hp,ha,_⟩ := test R hR
    obtain ⟨T,ht⟩ := ha.uniform
    filter_upwards [hp.terminal,(Cutoff.length_tendsto (u := u)).eventually
      (eventually_ge_atTop T)] with i hi hi'
    intro b hb
    exact (ht _ _ _ _ _ hi' (hi b hb)).1
  · intro R hR
    obtain ⟨scope,hp,ha,_⟩ := test R hR
    obtain ⟨T,ht⟩ := ha.uniform
    filter_upwards [hp.recorded,Seed.record_limit T] with j hj' hs
    filter_upwards [hj',hs] with i hi hh
    intro b hb k hk x p hv
    have hl : T ≤ p.i.length := by rw [p.size.length]; exact hh k hk
    exact (ht _ _ _ _ _ hl (hi b hb k hk hv)).1

theorem history (hB : 0 < B) :
    q.HistoryPaths φ W u d B s m mesh align := by
  obtain ⟨σ,hσ,hp⟩ := h.surveyed hB
  refine ⟨h.single,σ,hσ,?_⟩
  intro R hR
  obtain ⟨scope,ha,_,A,δ,ρ,κ,C,r,w,J,hA,hδ,hρ,hρ',hκ,hC,hr,hs,hw,hh⟩ := hp R hR
  refine ⟨A,δ,ρ,κ,C,r,w,J,hA,hδ,hρ,hρ',hκ,hC,hr,hs,hw,?_⟩
  obtain ⟨T,ht⟩ := ha.uniform
  have hu : q.UniformAlarms φ W d B s m scope T := by
    intro N i c x G hG hl hv
    exact (ht _ _ _ _ _ hl hv).1
  filter_upwards [hh,scale_tendsto.eventually (eventually_ge_atTop T)] with j hj htop
  have htop' := htop.trans (scale_mono (Nat.le_succ j))
  filter_upwards [hj] with t hp'
  intro a a' ha ha'
  obtain ⟨hy,h₂,h₃⟩ := hp' a a' ha ha'
  refine ⟨hy,fun h => ?_,fun h => ?_⟩
  · obtain ⟨hm,hx,hz⟩ := h₂ h
    exact ⟨hm,q.scoped_cross φ W d B s m mesh scope align _ _ (j+1) j hu htop' hx,
      q.scoped_cross φ W d B s m mesh scope align _ _ (j+1) (j+1) hu htop' hz⟩
  · obtain ⟨hm,he,hd⟩ := h₃ h
    exact ⟨hm,he,q.scoped_cross φ W d B s m mesh scope align _ _ j j hu htop hd⟩

theorem joint (hB : 0 < B) :
    q.JointPaths φ (Seed.copy W 0) u (q.physicalDirections φ W d B s m mesh align) :=
  ((h.history hB).rows hB h.profiles h.basis.normalized).paths hB h.basis.normalized

end SurveyTests

open ShortTest

variable {q φ W d B s m mesh align u} [StandardBorelSpace Ω] [Nonempty Ω]

theorem SurveyTests.expansion (data : q.SurveyTests φ W d B s m mesh align u)
    (hB : 0 < B)
    (ht : ∀ᶠ j in atTop, ∀ p : Record.Point (scale j) q.L, Available W φ d s m p B) :
    q.ExpansionTests φ (Seed.copy W 0) u := by
  have hc := data.continuation hB
  have ha := data.alarms
  have hm := (Classical.choice data.family).moving
  intro i a x hi hx
  obtain ⟨t,v,hpos,hgap,hu,hsmall,hk,hh⟩ := data.short i a x hi hx
  have hn := q.numerical φ W u d s m data.single ha hi hx ((q.model φ (Seed.copy W 0)).diverges.comp hi)
  have hg := q.genuine φ W u hc i a x hi hx
  refine ⟨t,6*d.s.β,shortLimits d s,hpos,s.setup.loss,s.δ,s.setup.potential,v.K,v.ρ,
    hgap,hu,hsmall,by linarith only [s.beta,hsmall],s.pos,v.bound,v.signal,?_⟩
  filter_upwards [ht,hn,hg,hh,scale_tendsto.eventually (short_thresholds s.setup v hsmall hu)]
    with j h₁ h₂ h₃ h₄ h₅
  filter_upwards [h₂,h₃,h₄] with n he hy htest
  obtain ⟨hv,hr⟩ := he hy
  let p := q.Mark (i n) (a n) j
  have h₀ := h₁ p
  let r := mesh j p.i h₀.layers.1.grid_exists
  intro z
  refine ⟨recordedLayers W φ d s m p h₀.layers hv hr (h₀.aux hv) h₀.range.grid.fits r,?_⟩
  intro hp
  have hw := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hpos.le) (scale_pos j).le)
  exact m.short_expansion W φ d s p h₀ hv hr r hp hm hk h₅ hw (htest hy h₀ hv hr hp)

end Critical.Trajectory.Chart


