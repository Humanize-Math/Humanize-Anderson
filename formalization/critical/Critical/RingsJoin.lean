import Critical.RingsResolve

/-! The projected two-sided tests produce the old implicit-section
tests at all sufficiently late dyadic endpoints. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Filter Readout Shield Shield.Method Modes Set
open scoped FixedMass InnerProductSpace Interval Topology
local instance ringsJoinInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 240000
set_option synthInstance.maxHeartbeats 95000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (d : LocalPlan (q.rate/2)) (B : ℝ) (s : Seed.Plan d.s.β) (m : Method s.setup)
  (mesh : q.RadialChoice d B s)
  (scope : Alarm.Course (Space Ω) m → Prop)
  (align : ℕ → Record.Box → Record.Box → ℝ)


open Vary Vary.Gauge Body.Link

variable {q W φ d B s m mesh scope align} {u U σ : ℝ}

theorem OffFacets.lifts (h : q.OffFacets φ W d B s m mesh scope align u U σ)
    (hU : 0 < U) (hp : q.SinglePath u) (g : Alarm.Family m)
    (hh : 103 < m.H) (hb : 0 < B) (hδ : s.δ ≤ d.s.β)
    (hu : d.s.β ≤ 1/100000000) (hT : TalentiSharpSobolev4)
    (norms : Collar.normalized m) (hc : Alarm.OffBall.Clipping W φ 64 B)
    (hc' : Alarm.OffBall.Clipping W φ (|m.badRate|+12) B) :
    q.OffLifts φ W d B s m mesh scope align u U σ := by
  refine (h.and_eventually (transverse_regions W φ m g norms hh hb hδ hu hT hc hc')).mono ?_
  rintro R ⟨h,hR⟩
  refine (h.and_eventually hR).mono ?_
  rintro T ⟨⟨A,δ,ρ,κ,C,r,w,f,hA,h₁,h₂,h₃,h₄,h₅,h₆,h₇,hedges⟩,ht⟩
  refine ⟨A,δ,ρ,κ,C,r,w,f,hA,h₁,h₂,h₃,h₄,h₅,h₆,h₇,?_⟩
  obtain ⟨J,M,M',hw⟩ := ht.exists
  obtain ⟨D,_,hD,_,he⟩ := hp.propagate hU
  have ha := hp.defect hU (show 0 < 2*(d.s.β/2)/1000 by have := s.beta; positivity)
  have hf : Tendsto Prod.fst (Cutoff.approach u ×ˢ Cutoff.approach u)
      (Cutoff.approach u) := tendsto_fst
  have hs : Tendsto Prod.snd (Cutoff.approach u ×ˢ Cutoff.approach u)
      (Cutoff.approach u) := tendsto_snd
  filter_upwards [hedges,he,ha,hw D] with j hj hv hc hreg
  have hg := ((q.model φ (Seed.copy W 0)).diverges (u := u)).eventually
    (eventually_gt_atTop (j+1))
  filter_upwards [hj,hf.eventually hv,hs.eventually hv,hf.eventually hc,hs.eventually hc,
    hf.eventually hg,hs.eventually hg] with t hsides hi hi' hclock hclock' hx hx'
  intro a a' hx₀ hx₁
  change j+1 < t.1.last at hx
  change j+1 < t.2.last at hx'
  have hy : j < t.1.last := lt_trans (Nat.lt_succ_self _) hx
  have hy' : j < t.2.last := lt_trans (Nat.lt_succ_self _) hx'
  obtain ⟨⟨v,v',F,G,hs⟩,hr⟩ := hsides a a' hx₀ hx₁
  refine ⟨⟨v,v',F,G,⟨⟨(hreg.1 v).2 ?_,hs.lower⟩,⟨(hreg.2 v').2 ?_,hs.upper⟩,
    hs.first,hs.second⟩⟩,hr⟩
  · have hβ : 2*(d.s.β/2)/1000 ≤ 2*d.s.β/1000 := by linarith only [s.beta]
    exact ends hD.le ((hi a hx₀).matrix_bound hD le_rfl hy)
      ((hi' a' hx₁).matrix_bound hD le_rfl hy')
      ((hclock a hx₀ j (Finset.mem_Ico.mpr ⟨le_rfl,hy⟩)).trans hβ)
      ((hclock' a' hx₁ j (Finset.mem_Ico.mpr ⟨le_rfl,hy'⟩)).trans hβ)
  exact ends hD.le ((hi a hx₀).matrix_bound hD (Nat.le_succ _) hx)
    ((hi' a' hx₁).matrix_bound hD (Nat.le_succ _) hx')
    (hclock a hx₀ (j+1) (Finset.mem_Ico.mpr ⟨Nat.le_succ _,hx⟩))
    (hclock' a' hx₁ (j+1) (Finset.mem_Ico.mpr ⟨Nat.le_succ _,hx'⟩))

end Critical.Trajectory.Chart



