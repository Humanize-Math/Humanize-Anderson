import Critical.ContactSurveyTest
import Critical.JointScanChanges

/-! The screened operator at a probe time is the incoming value
of the corresponding scan interval. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 410000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N K B L : ℝ} (q : Plan β) (m : Method q.setup)
  (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
  (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)

open Alarm Topology


variable {W φ q m} {J : ℝ} {a : Course (Space Ω) m}
  {scope : Course (Space Ω) m → Prop} {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {rates : Contact.Rates} {e : TailRange}

open Alarm.Mass Alarm.Mass.Force Set
open OffBall.Source.Scan

open Contact.HeatBudget
variable {b : Visit (law P : Measure (Space Ω)) scope}

theorem stamp_bound (b : Visit (law P : Measure (Space Ω)) scope) (d : ℕ) :
    b.time ≤ Real.exp (2*d)*b.stamp d := by
  let r := full b
  have he (j : ℕ) : r.logRadius (b.j+1) ≤ j + r.logRadius (b.j-j+1) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.cast_succ]
      rcases lt_or_ge j b.j with hj | hj
      · have hk : b.j-j ≤ r.k := Nat.sub_le _ _
        have hh := duration r hk
        rw [show b.j-(j+1)+1 = b.j-j by omega]
        linarith only [ih,hh]
      · rw [Nat.sub_eq_zero_of_le hj] at ih
        rw [Nat.sub_eq_zero_of_le (hj.trans (Nat.le_succ j))]
        linarith only [ih]
  have hi := Real.exp_le_exp.mpr (he d)
  rw [Real.exp_add] at hi
  have hh := pow_le_pow_left₀ (Real.exp_pos _).le hi 2
  rw [mul_pow] at hh
  change radiusTime (r.logRadius (b.j+1)) ≤ Real.exp (d:ℝ)^2 *
    radiusTime (r.logRadius (b.j-d+1)) at hh
  rw [r.time,r.time,← Real.exp_nat_mul] at hh
  norm_num only [Nat.cast_ofNat] at hh
  exact hh

theorem stamp_field (h : b.p.Origin W φ L B) (d : ℕ) :
    courseField b.p (b.j-d) (top b d) = b.effAt d := by
  have hj : b.j-d ≤ (full b).k := Nat.sub_le _ _
  exact (track_field (full b) h hj (right_mem_Icc.mpr ((full b).ordered _ hj))).trans
    (top_field h.regular d)

theorem stamp_control (h : b.p.Origin W φ L B) (hmv : MovingProbes m) (d : ℕ) :
    Controlled (b.effAt d) ∧ Stationary (supply P) (b.effAt d) (top b d) := by
  let r := full b
  have hj : b.j-d ≤ r.k := Nat.sub_le _ _
  have hx : top b d ∈ Icc (r.logRadius (b.j-d)) (r.logRadius (b.j-d+1)) :=
    right_mem_Icc.mpr (r.ordered _ hj)
  rw [← top_field h.regular]
  obtain ⟨C,hC,hb⟩ := r.bounded h hj
  refine ⟨⟨r.measurable_field h.regular hj hx,⟨C,hC,fun z g =>
    ((r.field _ _ z).le_opNorm g).trans (mul_le_mul_of_nonneg_right (hb _ hx z).1
      (norm_nonneg _))⟩,r.field_symm h hj hx⟩,?_⟩
  obtain ⟨c,hc⟩ := h.born
  obtain ⟨hl,hu⟩ := r.interval hx
  obtain ⟨T,hm,he,ht⟩ := hc.smooth_tape hmv (hj.trans_lt b.inside) hl hu (r.experiment h hj hx)
  exact Force.tape_stationary W φ b.p.i m b.p.r _ T hm he ht _

end Critical.Shield.Method
