import Critical.ShortRunPass
import Critical.ContactRoute

/-! Short observations along bounded mass sequences. All layers and
both time indices are fixed by the same mesh as the path comparison. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Filter Topology Readout Shield Shield.Method ShortTest
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 410000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (u : ℝ) (d : LocalPlan (q.rate/2)) (B : ℝ) (s : Seed.Plan d.s.β) (m : Method s.setup)
  (mesh : q.RadialChoice d B s)


def SpatialTests : Prop :=
  ∀ (i : ℕ → Cutoff) (a : ℕ → ℝ) (x : ℝ),
    Tendsto i atTop (Cutoff.approach u) → Tendsto a atTop (𝓝 x) →
    ∃ (t : ℝ) (v : ShortAt.BoxScale) (ht : 0 < t),
      18*t < (q.rate/2)/2 ∧ t < 1 ∧ 50*d.s.β < t ∧ ShortAt.Enough s.δ v.K ∧
      ∀ᶠ j in atTop, ∀ᶠ n in atTop, q.Genuine (i n) (a n) j →
        let p := q.Mark (i n) (a n) j
        ∀ (h : Available W φ d s m p B) (hv : RecordValid d s p)
          (ha : RecordBound W φ d s m p B)
          (hp : Record.Parameters φ (Seed.copy W 0) p d.s.β d.s.β),
          m.ShortChecks W φ d s p h hv ha (mesh j p.i h.layers.1.grid_exists) hp v
            (q.testPoint (i n) (a n) j) (Real.exp_pos (-t*scale j)) (Real.exp_le_one_iff.mpr
              (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) (scale_pos j).le))

variable {q φ W u B s m d mesh}

theorem AlarmLimits.moving (h : q.AlarmLimits φ W u s m B) : Alarm.MovingProbes m := by
  obtain ⟨_,_,_,_,_,a⟩ := h.tests 1 zero_lt_one
  exact (Classical.choice a.family).moving

variable [StandardBorelSpace Ω] [Nonempty Ω]

theorem SpatialTests.expansion (h : q.SpatialTests φ W u d B s m mesh)
    (hc : q.Continuation φ (Seed.copy W 0) u) (hs : q.SinglePath u)
    (ha : q.AlarmLimits φ W u s m B) (hT : TalentiSharpSobolev4)
    (ht : ∀ᶠ j in atTop, ∀ p : Record.Point (scale j) q.L, Available W φ d s m p B) :
    q.ExpansionTests φ (Seed.copy W 0) u := by
  intro i a x hi hx
  obtain ⟨t,v,hpos,hgap,hu,hsmall,hk,hh⟩ := h i a x hi hx
  have hn := q.numerical φ W u d s m hs (ha.alarms hT) hi hx ((q.model φ (Seed.copy W 0)).diverges.comp hi)
  have hg := q.genuine φ W u hc i a x hi hx
  refine ⟨t,6*d.s.β,shortLimits d s,hpos,s.setup.loss,s.δ,s.setup.potential,v.K,v.ρ,
    hgap,hu,hsmall,by linarith only [s.beta,hsmall],s.pos,v.bound,v.signal,?_⟩
  filter_upwards [ht,hn,hg,hh,scale_tendsto.eventually (short_thresholds s.setup v hsmall hu)]
    with j h₁ h₂ h₃ h₄ h₅
  filter_upwards [h₂,h₃,h₄] with n he hy hm
  obtain ⟨hv,hr⟩ := he hy
  let p := q.Mark (i n) (a n) j
  have h₀ := h₁ p
  let r := mesh j p.i h₀.layers.1.grid_exists
  intro z
  refine ⟨recordedLayers W φ d s m p h₀.layers hv hr (h₀.aux hv) h₀.range.grid.fits r,?_⟩
  intro hp
  have hw := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hpos.le) (scale_pos j).le)
  exact m.short_expansion W φ d s p h₀ hv hr r hp ha.moving hk h₅ hw (hm hy h₀ hv hr hp)

end Critical.Trajectory.Chart
