import Critical.FastModes
import Critical.AlarmOffFixed

noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Shield Shield.Method Filter Set
open scoped FixedMass InnerProductSpace Interval Topology
local instance transitEndCompareInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 95000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (d : LocalPlan (q.rate/2)) (B : ℝ) (s : Seed.Plan d.s.β) (m : Method s.setup)
  (mesh : q.RadialChoice d B s)


variable (align : ℕ → Record.Box → Record.Box → ℝ)
  {scope : Alarm.Course (Space Ω) m → Prop} {u σ : ℝ}

/-- The two-cutoff histories use only the cross-path comparison.
The within-cutoff budget is independent of every probe exponent here. -/
theorem direct_joint (ha : SurveyBounds W φ m (q.L+1) B scope (|m.badRate|+12))
    (hB : 0 < B) (hp : q.SinglePath u) (g : Alarm.Family m)
    (hh : 103 < m.H) (hδ : s.δ ≤ d.s.β)
    (hu : d.s.β ≤ 1/100000000) (hT : TalentiSharpSobolev4)
    (norms : Collar.normalized m) (hc : Alarm.OffBall.Clipping W φ 64 B)
    (hc' : Alarm.OffBall.Clipping W φ (|m.badRate|+12) B)
    (hσ : 0 < σ)
    (hm : ∀ U, 0 < U → q.OffModes φ W d B s m mesh scope align u U σ) :
    q.JointPaths φ (Seed.copy W 0) u (q.physicalDirections φ W d B s m mesh align) := by
  suffices hh : q.HistoryPaths φ W u d B s m mesh align from
    (hh.rows hB g.profiles norms).paths hB norms
  obtain ⟨κ₀,hκ,T,hsmall⟩ := ha.small
  have he : ∀ᶠ N in atTop, q.OffEstimate φ W d B s m scope κ₀ N := by
    filter_upwards [eventually_ge_atTop T] with N hN
    intro i c x G hG hn r hs
    have hu := ha.origin _ (hs hn r)
    exact hsmall _ _ _ _ _ _ _ (hN.trans hu.start.low) (hs hn r)
  obtain ⟨J,hJ⟩ := q.ball_estimate φ W d B s m scope hB g.profiles ha.origin ha.trust hκ hκ
  refine ⟨hp,σ,hσ,?_⟩
  intro U hU
  have hpairs := ((hm U hU).facets hU hp g hh hB hδ hu hT norms hc hc').pairs
    hU hp g hh hB hδ hu hT norms hc hc'
  obtain ⟨A,δ,ρ,κ,C,r,w,f,hA,hδ,hρ,hρ',hκ,hC,hr,hs,hh⟩ := hpairs
  obtain ⟨k,hk⟩ := eventually_atTop.mp (scale_tendsto.eventually
    (he.and ((hJ f).and (eventually_ge_atTop 1))))
  refine ⟨A,δ,ρ,κ,C,r,max w (Ladder.price (2*J)),J,hA,hδ,hρ,hρ',hκ,hC,hr,hs,le_max_right _ _,?_⟩
  obtain ⟨T,ht⟩ := ha.uniform
  have hu : q.UniformAlarms φ W d B s m scope T := by
    intro N i c x G hG hl hv
    exact (ht _ _ _ _ _ hl hv).1
  filter_upwards [hh,eventually_ge_atTop k,scale_tendsto.eventually (eventually_ge_atTop T),
    q.packed_step φ W d B s m mesh align scope hB g.profiles ha.origin ha.trust J f]
    with j hj hkj htop hv
  obtain ⟨e,b,hN⟩ := hk j hkj
  obtain ⟨e',b',_⟩ := hk (j+1) (hkj.trans (Nat.le_succ j))
  have htop' := htop.trans (scale_mono (Nat.le_succ j))
  filter_upwards [hj] with t hp'
  intro a a' ha ha'
  obtain ⟨hy,h₂,h₃⟩ := hv (((hp' a a' ha ha').ball e e').packed b b' hN)
  refine ⟨hy,fun h => ?_,fun h => ?_⟩
  · obtain ⟨hm,hx,hz⟩ := h₂ h
    exact ⟨hm,q.scoped_cross φ W d B s m mesh scope align _ _ (j+1) j hu htop' hx,
      q.scoped_cross φ W d B s m mesh scope align _ _ (j+1) (j+1) hu htop' hz⟩
  · obtain ⟨hm,he,hd⟩ := h₃ h
    exact ⟨hm,he,q.scoped_cross φ W d B s m mesh scope align _ _ j j hu htop hd⟩

end Critical.Trajectory.Chart

