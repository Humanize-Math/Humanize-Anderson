import Critical.AlarmOffFixed
import Critical.ShortCubicFree
import Critical.SpatialAnchorChart
import Critical.ShortLocalChart
import Critical.ShortProbeChart

noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Shield Shield.Method Filter Set
open scoped FixedMass InnerProductSpace Interval Topology
local instance transitEndObserveInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 95000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (d : LocalPlan (q.rate/2)) (B : ℝ) (s : Seed.Plan d.s.β) (m : Method s.setup)
  (mesh : q.RadialChoice d B s)


variable {scope : Alarm.Course (Space Ω) m → Prop} {u : ℝ}

theorem direct_alarms (hbasis : m.ReadyBasis φ (q.L+1) B)
    (ha : SurveyBounds W φ m (q.L+1) B scope (|m.badRate|+12))
    (test : ∀ R : ℝ, 0 < R → q.Sampled φ W u s m B R scope) :
    q.Alarms φ W u B s m := by
  obtain ⟨T,ht⟩ := ha.uniform
  refine ⟨hbasis,?_,?_⟩
  · intro R hR
    have hp := test R hR
    filter_upwards [hp.terminal,(Cutoff.length_tendsto (u := u)).eventually
      (eventually_ge_atTop T)] with i hi hi'
    intro b hb
    exact (ht _ _ _ _ _ hi' (hi b hb)).1
  · intro R hR
    have hp := test R hR
    filter_upwards [hp.recorded,Seed.record_limit T] with j hj' hs
    filter_upwards [hj',hs] with i hi hh
    intro b hb k hk x p hv
    have hl : T ≤ p.i.length := by rw [p.size.length]; exact hh k hk
    exact (ht _ _ _ _ _ hl (hi b hb k hk hv)).1

open ShortTest FirstContact

variable [StandardBorelSpace Ω] [Nonempty Ω]

theorem direct_spatial {J T A : ℝ} {e : TailRange} {rates : Contact.Rates}
    (data : Tilt.Data W φ m q.L B J T rates e (|m.badRate|+12))
    (hb : 0 < B) (g : Alarm.Family m)
    (hscarce : Spatial.ScarceAt W φ m q.L B J A) (hA : T ≤ A)
    (test : ∀ R : ℝ, 0 < R → q.Sampled φ W u s m B R (Half.Domain W φ m q.L B J T)) :
    q.SpatialTests φ W u d B s m mesh := by
  have hsur := Half.range data.peel data.seeds data.close data.high
  have h₀ : q.CubicSpatial φ W u d B s m mesh :=
    CubicSpatial.automatic data.close hb g hsur data.bounds test
  have h₁ := h₀.anchor data.close hb g hsur data.bounds test
  have h₂ := h₁.paired data.close hscarce data.bounds le_rfl hA test
  exact (h₂.core data.close).spatial (J := J) data.close
    (fun R hR => ⟨T,_,rates,e,test R hR,hsur,data.bounds⟩)

theorem direct_expansion (g : Alarm.Family m)
    (hc : q.Continuation φ (Seed.copy W 0) u)
    (hsingle : q.SinglePath u)
    (ha : q.Alarms φ W u B s m) (hshort : q.SpatialTests φ W u d B s m mesh)
    (ht : ∀ᶠ j in atTop, ∀ p : Record.Point (scale j) q.L, Available W φ d s m p B) :
    q.ExpansionTests φ (Seed.copy W 0) u := by
  have hm := g.moving
  intro i a x hi hx
  obtain ⟨t,v,hpos,hgap,hu,hsmall,hk,hh⟩ := hshort i a x hi hx
  have hn := q.numerical φ W u d s m hsingle ha hi hx ((q.model φ (Seed.copy W 0)).diverges.comp hi)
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

