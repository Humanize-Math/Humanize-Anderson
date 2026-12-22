import Critical.FastFaces
import Critical.RingsResolve

/-! Reconstruction of the fixed-measurement comparison on the
two actual dyadic radii, including the case of zero chord length. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Filter Readout Shield Shield.Method Modes Set
open scoped FixedMass InnerProductSpace Interval Topology
local instance fastJoinedInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def FourReadings {β : ℝ} {s : Seed.Plan β} (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method s.setup) (B R T : ℝ)
    (p z : ℕ → Record.Box) (j : ℕ) (A δ κ D ξ : ℝ) : Prop :=
  ∃ (v : Gauge W φ m B (scale j)) (v' : Gauge W φ m.half B (scale (j+1))), ∃ F G,
    Samples v v' R T (p j) (z j) (p (j+1)) (z (j+1)) F G A δ κ D ξ

def OffMeasured (u U σ : ℝ) : Prop :=
  ∃ᶠ R : ℝ in atTop, ∃ᶠ T : ℝ in atTop,
  ∃ (A δ ρ κ C r w D ξ : ℝ) (f : ℕ), 1 ≤ A ∧ 0 < δ ∧ 0 < ρ ∧ ρ < 1 ∧ 0 < κ ∧ 0 < C ∧ 0 < r ∧
      20*r ≤ 1 ∧ 0 < D ∧ 2*ξ+δ < 1/2 ∧
    ∀ᶠ j in atTop, ∀ᶠ t in (Cutoff.approach u ×ˢ Cutoff.approach u),
      ∀ a a' : ℝ, |a| ≤ U → |a'| ≤ U →
        let p := q.record t.1 ((q.plan t.1).base + t.1.width*a)
        let z := q.record t.2 ((q.plan t.2).base + t.2.width*a')
        FourReadings W φ m B R T p z j A δ κ D ξ ∧
        q.OffResets φ W d B s m mesh scope align p z j A ρ κ C r σ w f

variable {q W φ d B s m mesh scope align} {u U σ : ℝ}

theorem OffMeasured.facets (h : q.OffMeasured φ W d B s m mesh scope align u U σ)
    (hU : 0 < U) (hp : q.SinglePath u) :
    q.OffFacets φ W d B s m mesh scope align u U σ := by
  refine h.mono (fun R hR => hR.mono ?_)
  rintro T ⟨A,δ,ρ,κ,C,r,w,L,ξ,f,hA,h₁,h₂,h₃,h₄,h₅,h₆,h₇,hL,hξ,hedges⟩
  refine ⟨A,δ,ρ,κ,C,r,w,f,hA,h₁,h₂,h₃,h₄,h₅,h₆,h₇,?_⟩
  obtain ⟨P₀,hP⟩ := LinearFlow.Meter.control_exists hL
  have ht := LinearFlow.Meter.budget P₀ L (zero_lt_one.trans_le hA) hξ
  have hs' : Tendsto (fun j => scale (j+1)) atTop atTop :=
    scale_tendsto.comp (tendsto_add_atTop_nat 1)
  obtain ⟨D,_,hD,_,he⟩ := hp.propagate hU
  have ha := hp.defect hU (show 0 < 2*(d.s.β/2)/1000 by have := s.beta; positivity)
  have hf : Tendsto Prod.fst (Cutoff.approach u ×ˢ Cutoff.approach u)
      (Cutoff.approach u) := tendsto_fst
  have hs : Tendsto Prod.snd (Cutoff.approach u ×ˢ Cutoff.approach u)
      (Cutoff.approach u) := tendsto_snd
  filter_upwards [hedges,he,ha,scale_tendsto.eventually ht,
    scale_tendsto.eventually (sufficient D T),hs'.eventually (sufficient D T)]
    with j hj hv hc ht hw hw'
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
  refine ⟨⟨v,v',_,_,hs.facets hP (zero_le_one.trans hA) ht ?_ ?_ hw hw'⟩,hr⟩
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



