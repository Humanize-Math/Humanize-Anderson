import Critical.TransitJointCross
import Critical.TransitSameMode
import Critical.TransitRange

noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Shield Shield.Method Filter Set
open scoped FixedMass InnerProductSpace Interval Topology
local instance transitJointPairInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def IntervalPair (J H : ℝ) (a₀ : ℕ → Record.Box → Record.Box → ℝ) (p z : ℕ → Record.Box) (j : ℕ) (κ C r : ℝ) : Prop :=
  let Y := Record.Box.records.coordinates.Y p z
  let G := fun k => Record.Box.coordinates (z k) - Record.Box.coordinates (p k)
  let V := Seed.copy W 0
  (Secant.weight (scale j) (Y (j+1)) (G (j+1)) ≤ Real.exp (-κ*scale j/2) →
    q.IntervalTest φ W d B s m J H a₀ p z (j+1) j j ∧
    q.IntervalTest φ W d B s m J H a₀ p z (j+1) (j+1) j) ∧
  (Secant.weight (scale j) (Y j) (G j) ≤ Real.exp (-κ*scale j/2) →
    let base := q.point j (z j)
    let x := a₀ j (p j) (z j)
    ∃ hm : |x| ≤ q.L * Real.exp (2*scale j),
      let a : Record.Point (scale j) q.L := { base with c := x, mass := hm }
      RealAxis.Resets φ V ((q.point j (p j)).law φ V) (a.law φ V) (scale j) C r ∧
      q.IntervalTest φ W d B s m J H a₀ p z j j j)

def WindowFacts (p : ℕ → Record.Box) (j : ℕ) : Prop :=
  ∀ l, j ≤ l → l ≤ j+1 → q.ShortClock (q.point l (p l)) ∧ q.ExactAt φ W d B s m l (p l)

def Accurate (u U : ℝ) : Prop :=
  ∀ᶠ j in atTop, ∀ᶠ i in Cutoff.approach u,
    ∀ a : ℝ, |a| ≤ U → ∀ l, j ≤ l → l ≤ i.last →
      q.ExactAt φ W d B s m l (q.record i ((q.plan i).base+i.width*a) l)

variable {q φ W d B s m} {u U H κ C r c δ : ℝ}

theorem Accurate.facts (h : q.Accurate φ W d B s m u U) (hp : q.SinglePath u)
    (hU : 0 < U) :
    ∀ᶠ j in atTop, ∀ᶠ i in Cutoff.approach u, ∀ a : ℝ, |a| ≤ U →
      q.WindowFacts φ W d B s m (q.record i ((q.plan i).base+i.width*a)) j := by
  filter_upwards [h,hp.guard hU,Guard.sqrt_range q u] with j hj hv hh
  have hg := ((q.model φ (Seed.copy W 0)).diverges (u := u)).eventually
    (eventually_gt_atTop (j+1))
  filter_upwards [hj,hv,hh,hg] with i hi hu hs ht
  intro a ha l hl hk
  have hlt : l < i.last := hk.trans_lt ht
  have hc := (hs _ l hl hlt (hu a ha l hl hlt.le)).2
  rw [(q.point l (q.record i ((q.plan i).base+i.width*a) l)).size.length] at hc
  exact ⟨⟨hc.2,hc.1⟩,hi a ha l hl hlt.le⟩

theorem interval_step (a₀ : ℕ → Record.Box → Record.Box → ℝ) (hσ : 0 < q.massRate)
    (hseg : ∀ᶠ j in atTop, q.EndSegments φ W d B s m J H j)
    (hA : 1 ≤ A) (hr : 0 < r) (hs : 20*r ≤ 1) (hC : 0 < C) (hc : 2*c < r) :
    ∀ᶠ j in atTop, ∀ {p z : ℕ → Record.Box},
    q.WindowFacts φ W d B s m p j → q.WindowFacts φ W d B s m z j →
    LinearFlow.Comparison (firstChange j (p j) (z j)) (firstChange (j+1) (p (j+1)) (z (j+1)))
      (secondChange (p j) (z j)) (secondChange (p (j+1)) (z (j+1))) A (scale j) δ κ →
    q.IntervalPair φ W d B s m J H a₀ p z j κ C r →
    q.HeldPairStep φ (Seed.copy W 0)
      (q.physicalDirections φ W d B s m (q.radialChoice d B s) a₀)
      p z j A δ q.η κ c q.massRate := by
  filter_upwards [direct_cross a₀ hσ hseg,
    RealAxis.resets_mesh (φ := φ) (W := Seed.copy W 0) hr hs hC hc] with j hj hm
  intro p z hp hz hu hi
  obtain ⟨h₀,h₁⟩ := hz j le_rfl (Nat.le_succ j)
  obtain ⟨h₂,h₃⟩ := hz (j+1) (Nat.le_succ j) le_rfl
  have h₄ := (hp j le_rfl (Nat.le_succ j)).2
  have h₅ := (hp (j+1) (Nat.le_succ j) le_rfl).2
  refine ⟨hu,?_,?_⟩
  · intro h
    obtain ⟨hl,hh⟩ := hi.1 h
    exact ⟨hl.1,hj le_rfl (Nat.le_succ j) le_rfl hA h₂ hl h₄ h₁,
      hj (Nat.le_succ j) le_rfl le_rfl hA h₂ hh h₅ h₃⟩
  intro h
  obtain ⟨hx,hr',hl⟩ := hi.2 h
  exact ⟨hx,hm hr',hj le_rfl le_rfl (Nat.le_succ j) hA h₀ hl h₄ h₁⟩

end Critical.Trajectory.Chart
