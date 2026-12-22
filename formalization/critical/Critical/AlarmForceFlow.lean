import Critical.AlarmForceCost
import Critical.AlarmSourceFlow

/-! The covariance flow from the three local contractions. -/
noncomputable section
namespace Critical.Shield.Alarm
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Modes Method Readout Mass Set
open scoped FixedMass InnerProductSpace Topology
local instance forceFlowFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 920000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {b : ℕ → Visit (law P : Measure (Space Ω)) scope}


namespace Mass.Force

structure Budget {Z : Type} [MeasurableSpace Z] (μ : Measure Z) (V : Z → UnitTorusOperator)
    (a : RealAxis.HeatSymbol) (x b A B κ : ℝ) : Prop where
  third : ∀ p q, expense a x (side μ V x p q) ≤
    A / Real.exp x^4 * radial κ (Real.exp x) (p-q) / 2
  outer : ∀ p q, expense a x (outerError μ V x b p q) ≤
    B / Real.exp x^2 * radial κ (Real.exp x) (p-q) / 3
  inner : ∀ p q, expense a x (innerError μ V x b p q) ≤
    B / Real.exp x^2 * radial κ (Real.exp x) (p-q) / 3

theorem radial_swap (p q : UnitTorus) (κ w : ℝ) : radial κ w (q-p) = radial κ w (p-q) := by
  rw [radial,radial,dist_zero_right,dist_zero_right,norm_sub_rev]

theorem Budget.bounds {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
    {V D : Z → UnitTorusOperator} {a : RealAxis.HeatSymbol} {x b A B κ : ℝ}
    (d : Budget μ V a x b A B κ) (h : Inputs V D a x)
    (h₀ : ∀ p, (∫ z, evaluation μ D x z p ∂μ) = 0) : SourceBounds μ V D a x b A B κ := by
  constructor
  · intro p q
    refine (h.two_bound h₀ p q).trans ((add_le_add (d.third p q) (d.third q p)).trans_eq ?_)
    rw [radial_swap p q,add_halves]
  · filter_upwards [wick_ae a x] with p hp
    intro q
    rw [← hp q]
    refine (h.three_bound h₀ b q (q-p)).trans ((add_le_add
      (add_le_add (d.outer _ _) (d.outer _ _)) (d.inner _ _)).trans_eq ?_)
    rw [radial_swap q (q-p),sub_sub_cancel]
    ring

end Mass.Force

namespace Visit.Retained
variable (r : v.Retained)

local notation "N" => v.p.i.length
local notation "x₀" => r.logRadius 0

theorem inputs (h : v.p.Origin W φ L B) {j : ℕ} (hj : j ≤ r.k)
    {x : ℝ} (hx : x ∈ Icc (r.logRadius j) (r.logRadius (j+1))) :
    Force.Inputs (r.field j x) (r.velocity j x) v.p.a x :=
  ⟨r.observable h hj hx,r.observable_velocity h hj hx,r.measurable_field h.regular hj hx,
    r.field_symm h hj hx,fun _ => rfl⟩

structure KernelControl (H κ : ℝ) : Prop where
  positive : 0 ≤ H
  crude : ∀ j ≤ r.k, ∀ x ∈ Icc (r.logRadius j) (r.logRadius (j+1)),
    |r.level j x| ≤ H/Real.sqrt N ∧ |r.profile j x| ≤ H/Real.sqrt N/fourthRoot N
  force : ∀ j ≤ r.k, ∀ x ∈ Ioo (r.logRadius j) (r.logRadius (j+1)),
    Force.Budget (law P : Measure (Space Ω)) (r.field j x) v.p.a x (r.profile j x)
      (H/N/fourthRoot N) (H/N/N + H/N * Real.exp (-(x-x₀))) κ

theorem KernelControl.source {r : v.Retained} {H κ : ℝ}
    (d : r.KernelControl H κ) (h : v.p.Origin W φ L B) (hmv : MovingProbes m) :
    r.SourceControl H κ :=
  ⟨d.positive,d.crude,fun j hj x hx => (d.force j hj x hx).bounds
    (r.inputs h hj (Ioo_subset_Icc_self hx)) (r.smooth_center h hmv hj (Ioo_subset_Icc_self hx)).2⟩

end Visit.Retained

structure KernelSources (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (L B : ℝ) (step : ∀ n, (b n).Retained) : Prop where
  smooth : ∃ (A κ : ℝ) (e : ℕ → ℝ), 0 < κ ∧ Tendsto e atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
    (∃ c, (b n).p.Born W φ L B c ∧ |c-1| * (b n).p.i.ε^2 * Real.sqrt (length b n) ≤ A) ∧
    (step n).KernelControl (e n) κ

theorem KernelSources.anchors {step : ∀ n, (b n).Retained}
    (d : KernelSources W φ L B step) (hmv : MovingProbes m)
    (hl : Tendsto (length b) atTop atTop) (r : Reference b) : Anchors W φ L B step := by
  obtain ⟨A,κ,e,hκ,he,hs⟩ := d.smooth
  refine Columns.anchors (ColumnSources.columns ?_ hl) hmv hl r
  refine ⟨A,κ,e,hκ,he,?_⟩
  filter_upwards [hs] with n hn
  obtain ⟨c,hc,_⟩ := hn.1
  exact ⟨hn.1,hn.2.source hc.origin hmv⟩

end Critical.Shield.Alarm
