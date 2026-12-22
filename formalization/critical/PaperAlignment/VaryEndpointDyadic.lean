import PaperAlignment.VaryEndpointShort

/-! Expansion on a sequence of selected dyadic records. The dummy
terminal variable is not used in the short test at a fixed record. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Filter Topology Modes Readout Shield Shield.Method ShortTest
open scoped FixedMass
local instance endpointShortDyadicFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 900000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (u : ℝ) (d : LocalPlan (q.rate/2)) (B : ℝ) (s : Seed.Plan d.s.β) (m : Method s.setup)
  (mesh : q.RadialChoice d B s)





variable {q φ W u B s m d}
variable [StandardBorelSpace Ω] [Nonempty Ω]

theorem OnDyadic.expansion {J J' A A' H : ℝ} {r : FirstContact.Contact.Rates} {e : TailRange}
    (hs : q.OnDyadic φ W d B s m J A)
    (hd : d.s.β ≤ 10*s.δ) (hB : 0 < B) (g : Alarm.Family m)
    (hu : SurveyRange W φ m q.L B J (Half.Domain W φ m q.L B J A) r e)
    (hh : SurveyBounds W φ m (q.L+1) B (Half.Domain W φ m q.L B J A) H)
    (hc : Spatial.ScarceAt W φ m q.L B J' A') (hj : J ≤ J') (ha' : A ≤ A')
    (ht : ∀ᶠ j in atTop, ∀ p : Record.Point (scale j) q.L, Available W φ d s m p B)
    (hvalid : ∀ᶠ j in atTop, ∀ i a, RecordValid d s (q.Mark i a j))
    (hgen : ∀ i a j, q.Genuine i a j) :
    q.ExpansionTests φ (Seed.copy W 0) u := by
  let mesh := q.radialChoice d B s
  have h₃ : q.CubicSpatial φ W u d B s m mesh := CubicSpatial.automatic_dyadic hd hB g hu hh hs
  have h₄ := h₃.masses_dyadic hd hB g.profiles hu hh hs
  have h₅ := h₄.anchor_dyadic hd g.moving hu hh hs
  have h₆ := h₅.paired_dyadic hd hc hh hj ha' hs
  have h := (h₆.core hd).spatial_dyadic hd hu hh hs
  obtain ⟨T,hT⟩ := hh.uniform
  intro i a x hi hx
  obtain ⟨t,v,hpos,hgap,hu,hsmall,hk,hh⟩ := h i a x hi hx
  refine ⟨t,6*d.s.β,shortLimits d s,hpos,s.setup.loss,s.δ,s.setup.potential,v.K,v.ρ,
    hgap,hu,hsmall,by linarith only [s.beta,hsmall],s.pos,v.bound,v.signal,?_⟩
  unfold OnDyadic at hs
  filter_upwards [ht,hvalid,hs,hh,scale_tendsto.eventually (short_thresholds s.setup v hsmall hu),
    scale_tendsto.eventually (eventually_ge_atTop T)] with j h₁ h₂ h₃ h₄ h₅ h₆
  filter_upwards [h₄] with n hm
  let p := q.Mark (i n) (a n) j
  have hv := h₂ (i n) (a n)
  have he : T ≤ p.i.length := by rw [p.size.length]; exact h₆
  have hr : RecordBound W φ d s m p B := (hT _ _ _ _ _ he (h₃ (i n) (a n))).1
  have h₀ := h₁ p
  let r := mesh j p.i h₀.layers.1.grid_exists
  intro z
  refine ⟨recordedLayers W φ d s m p h₀.layers hv hr (h₀.aux hv) h₀.range.grid.fits r,?_⟩
  intro hp
  have hw := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hpos.le) (scale_pos j).le)
  exact m.short_expansion W φ d s p h₀ hv hr r hp g.moving hk h₅ hw
    (hm (hgen _ _ _) h₀ hv hr hp)

end Critical.Trajectory.Chart
