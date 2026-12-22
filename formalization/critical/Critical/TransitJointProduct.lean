import Critical.TransitJointAlternative
import Critical.TransitJointPair

/-! Compare both actual cutoff records at once. The lower and upper
intervals use the same clock, exact readings, and endpoint estimates. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Shield Shield.Method Filter Set
open scoped FixedMass InnerProductSpace Interval Topology
local instance transitJointProductInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 95000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (d : LocalPlan (q.rate/2)) (B : ℝ) (s : Seed.Plan d.s.β) (m : Method s.setup)

open Alarm Alarm.Selection
variable {J A : ℝ}



open Vary Vary.Gauge Body.Link

def ProductModes (J H u U : ℝ) (a₀ : ℕ → Record.Box → Record.Box → ℝ) : Prop :=
  ∃ᶠ R : ℝ in atTop, ∃ᶠ T : ℝ in atTop,
  ∃ A δ κ C r D ξ : ℝ, 1 ≤ A ∧ 0 < δ ∧ 0 < κ ∧ 0 < C ∧ 0 < r ∧
      20*r ≤ 1 ∧ 0 < D ∧ 2*ξ+δ < 1/2 ∧ δ < 1 ∧ Ample (A/2) ∧ D ≤ (A/2)/4 ∧
    ∀ᶠ j in atTop, ∀ᶠ t in (Cutoff.approach u ×ˢ Cutoff.approach u),
      ∀ a a' : ℝ, |a| ≤ U → |a'| ≤ U →
        let p := q.record t.1 ((q.plan t.1).base + t.1.width*a)
        let z := q.record t.2 ((q.plan t.2).base + t.2.width*a')
        FourModes W φ m B R T p z j A δ κ D ξ ∧
        q.IntervalPair φ W d B s m J H a₀ p z j κ C r

variable {q φ W d B s m} {u U H : ℝ}

theorem ProductModes.joint {a₀ : ℕ → Record.Box → Record.Box → ℝ}
    (h : q.ProductModes φ W d B s m J H u U a₀)
    (hU : 0 < U) (hp : q.SinglePath u) (hacc : q.Accurate φ W d B s m u U)
    (hη : 0 < q.η) (hσ : 0 < q.massRate)
    (hseg : ∀ᶠ j in atTop, q.EndSegments φ W d B s m J H j)
    (hfast : ∀ᶠ R in atTop, ∀ᶠ T in atTop, Gauge.FastWindow W φ m B R T) :
    q.JointAt φ (Seed.copy W 0) u U q.massRate
      (q.physicalDirections φ W d B s m (q.radialChoice d B s) a₀) := by
  obtain ⟨R,h,hR⟩ := (h.and_eventually hfast).exists
  obtain ⟨T,⟨A,δ,κ,C,r,L,ξ,hA,h₁,h₄,h₅,h₆,h₇,hL,hξ,hu',hK,hP,hedges⟩,ht⟩ :=
    (h.and_eventually hR).exists
  let c := min q.massRate (r/4)
  have hc : 2*c < r := by
    linarith only [h₆,show c ≤ r/4 from min_le_right _ _]
  refine ⟨A,δ,q.η,κ,c,hA,h₁,hη,h₄,lt_min hσ (by positivity),min_le_left _ _,?_⟩
  obtain ⟨D,_,hD,_,he⟩ := hp.propagate hU
  have hw := ht.comparisons (κ := κ) hA h₁ hu' hL hξ hK hP D
  have hh := interval_step (δ := δ) (κ := κ) a₀ hσ hseg hA h₆ h₇ h₅ hc
  have ha := hp.defect hU (show 0 < 2*(d.s.β/2)/1000 by have := s.beta; positivity)
  have hf : Tendsto Prod.fst (Cutoff.approach u ×ˢ Cutoff.approach u)
      (Cutoff.approach u) := tendsto_fst
  have hs : Tendsto Prod.snd (Cutoff.approach u ×ˢ Cutoff.approach u)
      (Cutoff.approach u) := tendsto_snd
  filter_upwards [hedges,he,ha,hw,hh,hacc.facts hp hU] with j hj hv hc' hcomp hstep hfact
  have hg := ((q.model φ (Seed.copy W 0)).diverges (u := u)).eventually
    (eventually_gt_atTop (j+1))
  filter_upwards [hj,hf.eventually hv,hs.eventually hv,hf.eventually hc',hs.eventually hc',
    hf.eventually hg,hs.eventually hg,hf.eventually hfact,hs.eventually hfact] with t hsides hi hi' hclock hclock' hx hx' h₀ h₂
  intro a a' hx₀ hx₁
  change j+1 < t.1.last at hx
  change j+1 < t.2.last at hx'
  have hy : j < t.1.last := lt_trans (Nat.lt_succ_self _) hx
  have hy' : j < t.2.last := lt_trans (Nat.lt_succ_self _) hx'
  obtain ⟨hm,hr⟩ := hsides a a' hx₀ hx₁
  refine hstep (h₀ a hx₀) (h₂ a' hx₁) (hcomp _ _ ?_ ?_ hm) hr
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
