import Critical.AlarmForceLocal

/-! Spatial geometry for the two possible pairings. A common tree
majorant works after paying twice the length of the connector. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force
open MeasureTheory PAM4D FixedMass
open scoped FixedMass ComplexConjugate InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 620000

variable {κ w M E S T : ℝ} {a b c d : ℂ}

def arm (κ w : ℝ) (p q : UnitTorus) := Real.exp (-(2*κ)*(dist p q/w))

def fork (κ w : ℝ) (p q r : UnitTorus) := arm κ w p r * arm κ w p q

theorem arm_pos (κ w : ℝ) (p q : UnitTorus) : 0 < arm κ w p q := Real.exp_pos _

theorem fork_pos (κ w : ℝ) (p q r : UnitTorus) : 0 < fork κ w p q r :=
  mul_pos (arm_pos _ _ _ _) (arm_pos _ _ _ _)

structure Geometry (κ w : ℝ) (p q r s : UnitTorus) : Prop where
  left : fork κ w p q r ≤ loss κ w p q (r,s)
  right : fork κ w p q s ≤ loss κ w p q (r,s)
  direct : arm κ w p r * arm κ w s q ≤ loss κ w p q (r,s)
  cross : arm κ w q r * arm κ w s p ≤ loss κ w p q (r,s)

theorem geometry (hk : 0 < κ) (hw : 0 < w) (p q r s : UnitTorus) : Geometry κ w p q r s := by
  have aux (a b c d : UnitTorus)
      (h : dist p q + dist p r - 2*dist r s ≤ 2*(dist a b + dist c d)) :
      arm κ w a b * arm κ w c d ≤ loss κ w p q (r,s) := by
    simp only [arm,loss,← Real.exp_add,Real.exp_le_exp]
    rw [← mul_add,show -(2*κ)*(dist a b/w + dist c d/w) =
      -κ*(2*(dist a b + dist c d)/w) by ring]
    apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr hk.le)
    apply max_le (by positivity)
    rw [← add_div,← sub_div]
    exact div_le_div_of_nonneg_right h hw.le
  constructor
  · apply aux
    linarith only [dist_nonneg (x := p) (y := q),dist_nonneg (x := p) (y := r),
      dist_nonneg (x := r) (y := s)]
  · apply aux
    rw [dist_comm r s]
    linarith only [dist_triangle p s r,dist_nonneg (x := p) (y := q),
      dist_nonneg (x := s) (y := r),dist_nonneg (x := p) (y := s)]
  · apply aux
    linarith only [dist_triangle p r q,dist_triangle r s q,dist_nonneg (x := r) (y := s),
      dist_nonneg (x := s) (y := q)]
  · apply aux
    rw [dist_comm q r,dist_comm s p,dist_comm r s]
    linarith only [dist_triangle p s q,dist_triangle s r q,dist_triangle p s r,
      dist_nonneg (x := r) (y := q)]

structure Approx (x a : ℂ) (M E S : ℝ) : Prop where
  bound : ‖x‖ ≤ M*S
  leading : ‖a‖ ≤ M*S
  error : ‖x-a‖ ≤ E*S

theorem Approx.pair (h : Approx a c M E S) (k : Approx b d M E T) :
    pairError a b c d ≤ 2*M*E * (S*T) := by
  refine (add_le_add (mul_le_mul h.error k.bound (norm_nonneg _)
    ((norm_nonneg _).trans h.error)) (mul_le_mul h.leading k.error (norm_nonneg _)
    ((norm_nonneg _).trans h.leading))).trans_eq ?_
  ring

end Critical.Shield.Alarm.Mass.Force
