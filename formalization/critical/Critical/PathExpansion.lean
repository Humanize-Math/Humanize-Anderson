import Critical.PathUniform

/-! Short-time testing under the same activation estimates as those
used for the interior of every calibration interval. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Filter Readout Shield Shield.Method Modes Set
open scoped FixedMass InnerProductSpace Interval Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 530000
set_option synthInstance.maxHeartbeats 95000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (d : LocalPlan (q.rate/2)) (B : ℝ) (s : Seed.Plan d.s.β) (m : Method s.setup)
  (mesh : q.RadialChoice d B s)
  (align : ℕ → Record.Box → Record.Box → ℝ) (u : ℝ)
open ShortTest

variable {q φ W d B s m mesh align u} [StandardBorelSpace Ω] [Nonempty Ω]

theorem WindowTests.expansion (data : q.WindowTests φ W d B s m mesh align u)
    (hB : 0 < B) (hT : TalentiSharpSobolev4)
    (ht : ∀ᶠ j in atTop, ∀ p : Record.Point (scale j) q.L, Available W φ d s m p B) :
    q.ExpansionTests φ (Seed.copy W 0) u := by
  have hc := data.continuation hB hT
  have ha := data.alarms hT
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
