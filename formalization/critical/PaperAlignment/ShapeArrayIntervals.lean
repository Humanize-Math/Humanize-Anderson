import Critical.TransitJointMatched
import Critical.TransitArcModes

/-! A matched law at the lower end of one strip and the common mass
for the next strip come from the same one-scale adjustment. Neither
array has to belong to the installed chart. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Shield Shield.Method Filter Set
open scoped FixedMass InnerProductSpace Interval Topology
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 855000
set_option synthInstance.maxHeartbeats 95000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (d : LocalPlan (q.rate/2)) (B : ℝ) (s : Seed.Plan d.s.β) (m : Method s.setup)
open Alarm Alarm.Selection Vary Vary.Gauge Body.Link Vary.Batch
variable {J A H κ D : ℝ} {w z : ℕ → ℕ → Record.Box}

def ArrayReach (J H κ D : ℝ) : Prop :=
  ∀ᶠ l in atTop, ∀ {p y : Record.Box},
    q.ShortClock (q.point (l+1) p) → q.Started φ W d B s m ((3/2)*H) (q.point (l+1) p) l →
    q.ShortClock (q.point (l+1) y) → q.Started φ W d B s m ((3/2)*H) (q.point (l+1) y) l →
    Ends (d.s.β/2) D (l+1) p y → FastClose κ (l+1) p y →
      ∃ x, q.JointChoice φ W d B s m J (4*(2*H)) l p y x

structure StripRead (H D : ℝ) (p : ℕ → Record.Box) (l : ℕ) : Prop where
  start : q.Started φ W d B s m ((3/2)*H) (q.point (l+1) (p (l+1))) l
  low : q.LowError φ W d B s m p l
  facts : q.WindowFacts φ W d B s m p l
  edge : RegularEdge d.s.β D l p

variable {q φ W d B s m}

theorem StripRead.ends {p y : ℕ → Record.Box} {j : ℕ}
    (h : q.StripRead φ W d B s m H D p j) (h' : q.StripRead φ W d B s m H D y j) :
    Ends (d.s.β/2) D j (p j) (y j) ∧ Ends (d.s.β/2) D (j+1) (p (j+1)) (y (j+1)) :=
  ⟨⟨h.edge.1.left,h'.edge.1.left,h.edge.1.first,h'.edge.1.first⟩,
   ⟨h.edge.2.left,h'.edge.2.left,h.edge.2.first,h'.edge.2.first⟩⟩

theorem array_intervals (hσ : 0 < q.massRate) (hκ : 0 < κ)
    (hr : q.ArrayReach φ W d B s m J H κ D)
    (hw : ∀ᶠ j in atTop, ∀ᶠ n in atTop, q.StripRead φ W d B s m H D (w n) j)
    (hz : ∀ᶠ j in atTop, ∀ᶠ n in atTop, q.StripRead φ W d B s m H D (z n) j) :
    ∀ᶠ j in atTop, ∀ᶠ n in atTop, q.IntervalPair φ W d B s m J (4*(2*H))
      (q.dualAlign φ W d B s m J (4*(2*H))) (w n) (z n) j (24*κ)
      (Seed.View.D s.half) (q.jointRate d) := by
  have hε := (scale_exp_tendsto (show 0 < 8*(2*q.massRate) by positivity)).eventually
    (ge_mem_nhds (show (0:ℝ) < 1/2 by norm_num))
  have he := hr.and (hε.and (hw.and hz))
  obtain ⟨k,hk⟩ := eventually_atTop.mp he
  filter_upwards [eventually_gt_atTop k,close_scales hκ le_rfl] with j hj hcl
  cases j with
  | zero => omega
  | succ i =>
    obtain ⟨ha,he,hu,hv⟩ := hk i (by omega)
    obtain ⟨hb,hf,hu',hv'⟩ := hk (i+1) hj.le
    filter_upwards [hu,hv,hu',hv'] with n hp hy hp' hy'
    constructor
    · intro hc
      have hm := hb (hp'.facts _ (Nat.le_succ _) le_rfl).1 hp'.start
        (hy'.facts _ (Nat.le_succ _) le_rfl).1 hy'.start (hp'.ends hy').2
        (hcl (Nat.le_succ (i+1)) le_rfl hc)
      obtain ⟨hl,hh,_⟩ := dual_readings hσ hf hm hp'.low hy'.low
      exact ⟨hl,hh _ le_rfl (Nat.le_succ _)⟩
    intro hc
    have hm := ha (hp.facts _ (Nat.le_succ _) le_rfl).1 hp.start
      (hy.facts _ (Nat.le_succ _) le_rfl).1 hy.start (hp.ends hy).2
      (hcl le_rfl (Nat.le_succ (i+1)) hc)
    obtain ⟨_,hh,hs⟩ := dual_readings hσ he hm hp.low hy.low
    have ht := hh _ (Nat.le_succ _) le_rfl
    exact ⟨ht.1,hs ht.1,ht⟩

end Critical.Trajectory.Chart
