import Critical.JointOffGaussian

/-! Exact independence after deleting a ball in the original field.
The test moves with the site and the ball may have an unrelated center. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method
open scoped FixedMass Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 470000
set_option synthInstance.maxHeartbeats 92000

variable {β κ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {A : Set (Space Ω)}

theorem Shrink.independent (h : Shrink W φ v A κ) (z : UnitTorus) :
    ∃ y : UnitTorus, 0 < κ ∧ ∀ (f : C(UnitTorus,ℝ)) (a : ℝ),
      IndepSet A {ω | a < |shifted W φ v.p.i z (cutoff (κ*v.radius) y*f) ω|} (supply P) := by
  obtain ⟨l,hl,y,R,hR,hk,ha⟩ := h
  let d := m.padding φ v.p.i v.p.r l
  let u := κ*v.radius
  have hd : 0 ≤ d :=
    (mul_nonneg v.p.i.positive.le φ.radius_nonneg).trans (le_max_left _ _)
  have hu : 0 < u := lt_of_lt_of_le (add_pos_of_pos_of_nonneg hR hd) hk
  have hdu : d < u := lt_of_lt_of_le (lt_add_of_pos_left _ hR) hk
  have hκ : 0 < κ := pos_of_mul_pos_left hu v.radius_pos.le
  let C := (Metric.ball y (3*u))ᶜ
  let U := Metric.closedBall y u
  refine ⟨y+z,hκ,?_⟩
  intro f a
  refine m.localized_indep W φ v.p.i v.p.r (hl.trans v.inside)
    Metric.isClosed_closedBall.isCompact (show IsCompact C from
      Metric.isOpen_ball.isClosed_compl.isCompact) (U := U) (V := Uᶜ) ?_ ?_
    disjoint_compl_right ha ?_
  · intro x hx t ht
    apply Metric.mem_closedBall.mpr
    refine (dist_triangle t x y).trans ?_
    exact ((add_le_add (Metric.mem_closedBall.mp ht) (Metric.mem_closedBall.mp hx)).trans_eq
      (add_comm _ _)).trans hk
  · intro x hx t ht ht'
    apply hx
    apply Metric.mem_ball.mpr
    have h₀ : dist x t ≤ d := (dist_comm _ _).trans_le (Metric.mem_closedBall.mp ht)
    have h₁ : dist t y ≤ u := Metric.mem_closedBall.mp ht'
    exact (dist_triangle x t y).trans_lt (by linarith only [h₀,h₁,hdu,hu])
  let g := cutoff u (y+z)*f
  let Y (b : Tape l) := rawTest (coupling v.p.i.strength v.p.i.ε) g
    (Record.Point.translateField z (b 0))
  have hm : Measurable Y := (rawTest_measurable _ _).comp
    ((field_measurable z).comp (measurable_pi_apply _))
  refine ⟨{b | a < |Y b|},measurableSet_lt measurable_const hm.abs,rfl,?_⟩
  intro b b' he hb
  have heq : Y b = Y b' := by
    unfold Y rawTest
    congr 1
    refine integral_congr_ae (.of_forall fun x => ?_)
    change g x * (b 0 (x-z)).re = g x * (b' 0 (x-z)).re
    by_cases hx : x-z ∈ C
    · rw [he 0 (x-z) hx]
    have hxy : dist x (y+z) ≤ 3*u := by
      rw [← dist_sub_right x (y+z) z,add_sub_cancel_right]
      exact (Metric.mem_ball.mp (not_not.mp hx)).le
    rw [show g x = 0 by rw [show g = cutoff u (y+z)*f from rfl,ContinuousMap.mul_apply,
      cutoff_zero hu hxy,zero_mul]]
    simp
  change a < |Y b'|
  rw [← heq]
  exact hb

end Critical.Shield.Alarm.OffBall
