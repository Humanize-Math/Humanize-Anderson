import Critical.AlarmOffScope
import Critical.JointOffWindow

/-! The two-path estimates need only the uniform bounds from
the stopped induction. The subsequence used in its proof may
depend on the sequence of centers and conditional events. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Filter Readout Shield Shield.Method Modes Set
open scoped FixedMass InnerProductSpace Interval Topology
local instance alarmOffAssemblyInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

structure SurveyTests : Prop where
  size : 0 < q.L
  rate : 0 < q.rate
  small : 20*q.rate ≤ 1
  massRate : 0 < q.massRate
  power : 0 < q.η
  upper : q.η < 1
  shooting : ∃ b : MassBox φ, ∀ᶠ i in Cutoff.approach u,
    b.Initial i → Nonempty ((q.plan i).History b (Seed.copy W 0) i)
  last : q.LastRecord d u
  basis : m.ReadyBasis φ (q.L+1) B
  high : 103 < m.H
  single : q.SinglePath u
  short : q.SpatialTests φ W u d B s m mesh
  tests : ∃ σ : ℝ, 0 < σ ∧ ∀ R : ℝ, 0 < R →
    ∃ scope : Alarm.Course (Space Ω) m → Prop,
      q.Sampled φ W u s m B R scope ∧ SurveyBounds W φ m (q.L+1) B scope (|m.badRate|+12) ∧
      q.OffSteps φ W d B s m mesh align u scope R ∧
      q.OffPairs φ W d B s m mesh align u scope R σ

variable {q φ W d B s m mesh align u}


namespace SurveyTests
variable (h : q.SurveyTests φ W d B s m mesh align u)
include h

theorem family : Nonempty (Alarm.Family m) := by
  obtain ⟨_,_,test⟩ := h.tests
  obtain ⟨_,_,a,_⟩ := test 1 zero_lt_one
  exact a.family

theorem profiles : m.Profiles := h.family.elim fun f => f.profiles

theorem surveyed (hB : 0 < B) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ R : ℝ, 0 < R →
    ∃ scope : Alarm.Course (Space Ω) m → Prop,
      SurveyBounds W φ m (q.L+1) B scope (|m.badRate|+12) ∧
      q.WindowSteps φ W d B s m mesh align u scope R ∧
      q.WindowPairs φ W d B s m mesh align u scope R σ := by
  obtain ⟨σ,hσ,hp⟩ := h.tests
  refine ⟨σ,hσ,?_⟩
  intro R hR
  obtain ⟨scope,_,ha,hsteps,hpairs⟩ := hp R hR
  obtain ⟨κ₀,hκ,T,hT⟩ := ha.small
  have he : ∀ᶠ N in atTop, q.OffEstimate φ W d B s m scope κ₀ N := by
    filter_upwards [eventually_ge_atTop T] with N hN
    intro i c x G hG hn r hs
    have hu := ha.origin _ (hs hn r)
    exact hT _ _ _ _ _ _ _ (hN.trans hu.start.low) (hs hn r)
  obtain ⟨J,hJ⟩ := q.ball_estimate φ W d B s m scope hB h.profiles ha.origin ha.trust hκ hκ
  refine ⟨scope,ha,?_,?_⟩
  · obtain ⟨C,a,f,hC,steps⟩ := hsteps
    have h₀ := q.recovery φ W d B s m scope hB h.profiles ha.origin ha.trust J f
    obtain ⟨k,hk⟩ := eventually_atTop.mp (scale_tendsto.eventually
      (he.and ((hJ f).and (h₀.and (eventually_ge_atTop 1)))))
    refine ⟨C,max a (Ladder.price (2*J)),J,hC,le_max_right _ _,?_⟩
    filter_upwards [steps,eventually_ge_atTop k] with j hj hkj
    filter_upwards [hj] with i hi hready b hb x hx
    obtain ⟨hf,hu⟩ := hi hready b hb hx
    refine ⟨hf,?_⟩
    intro l hjl hli hl hv
    obtain ⟨h₁,h₂,h₃⟩ := hu l hjl hli hl hv
    have hkl := hkj.trans hjl
    obtain ⟨e,b,r,g⟩ := hk l hkl
    obtain ⟨e',b',r',_⟩ := hk (l+1) (hkl.trans (Nat.le_succ l))
    exact ⟨h₁,((h₂.ball e e').packed b b' g).scoped r r' g hli,h₃⟩
  · obtain ⟨A,δ,ρ,κ,C,r,w,f,hA,hδ,hρ,hρ',hκ,hC,hr,hs,hh⟩ := hpairs
    obtain ⟨k,hk⟩ := eventually_atTop.mp (scale_tendsto.eventually
      (he.and ((hJ f).and (eventually_ge_atTop 1))))
    refine ⟨A,δ,ρ,κ,C,r,max w (Ladder.price (2*J)),J,hA,hδ,hρ,hρ',hκ,hC,hr,hs,le_max_right _ _,?_⟩
    filter_upwards [hh,eventually_ge_atTop k,q.packed_step φ W d B s m mesh align scope
      hB h.profiles ha.origin ha.trust J f] with j hj hkj hu
    obtain ⟨e,b,g⟩ := hk j hkj
    obtain ⟨e',b',_⟩ := hk (j+1) (hkj.trans (Nat.le_succ j))
    filter_upwards [hj] with t hp'
    intro a a' ha ha'
    exact hu (((hp' a a' ha ha').ball e e').packed b b' g)

end SurveyTests
end Critical.Trajectory.Chart

