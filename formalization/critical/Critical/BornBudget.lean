import Critical.BornTrial

/-! Quadratic majorant for the trial defect. Here A is the square
of the microscopic noise strength and D is the inverse relative gap. -/
noncomputable section
namespace Critical.Trajectory.FirstContact
open PAM4D FixedMass MeasureTheory Modes Readout RealAxis RealAxis.HeatSymbol
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance bornBudgetFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000

namespace Born


def bill (A J D x v w : ℝ) :=
  (1+6*D*J^2)*A^2 + (1/A^2+3*D)*x +
    (A^2+J*A+6*D*J^2*A^2)*v + 3*D*w

theorem scalar_bill {A J D x u v w d : ℝ} (ha : 0 < A) (hd : 0 ≤ D)
    (hu : 0 ≤ u) (hv : u ≤ 1+v) (hd' : 0 ≤ d) (he : d ≤ x+J*A*u+w) :
    u*x + J*A*v^2 + D*d^2 ≤ bill A J D (x^2) (v^2) (w^2) := by
  have hh : u^2 ≤ 2+2*v^2 := by
    linarith only [pow_le_pow_left₀ hu hv 2,sq_nonneg (1-v)]
  have he' : d^2 ≤ 3*x^2 + 3*(J*A)^2*u^2 + 3*w^2 := by
    linarith only [pow_le_pow_left₀ hd' he 2,sq_nonneg (x-J*A*u),
      sq_nonneg (x-w),sq_nonneg (J*A*u-w)]
  have hx : u*x ≤ A^2/2*u^2 + 1/A^2*x^2 := by
    field_simp
    rw [le_div_iff₀ (by positivity)]
    linarith only [sq_nonneg (A^2*u-x),sq_nonneg x]
  have h₁ := mul_le_mul_of_nonneg_left hh (show 0 ≤ A^2/2 by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hh (show 0 ≤ D*3*(J*A)^2 by positivity)
  unfold bill
  linarith only [hx,h₁,h₂,mul_le_mul_of_nonneg_left he' hd]

theorem vector_bill {A J D t : ℝ} (ha : 0 < A) (hd : 0 ≤ D) (ht : 0 < t)
    {G M : UnitTorusOperator} (hg : ‖G‖ ≤ t*D) (hm : ∀ f, t*‖M f‖ ≤ J*A*‖f‖)
    {u v x w d : UnitTorusL2} (hu : ‖u‖ ≤ 1+‖v‖) (he : d = x-M u+w) :
    t*‖⟪u,x⟫_ℂ - ⟪v,M v⟫_ℂ + ⟪d,G d⟫_ℂ‖ ≤
      bill A J D ((t*‖x‖)^2) (‖v‖^2) ((t*‖w‖)^2) := by
  have hh : t*‖d‖ ≤ t*‖x‖+J*A*‖u‖+t*‖w‖ := by
    have h := (norm_add_le (x-M u) w).trans (add_le_add_right (norm_sub_le _ _) _)
    rw [he]
    linarith only [mul_le_mul_of_nonneg_left h ht.le,hm u]
  refine le_trans ?_ (scalar_bill ha hd (norm_nonneg u) hu (by positivity) hh)
  have hG := (G.le_opNorm d).trans (mul_le_mul_of_nonneg_right hg (norm_nonneg d))
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
    (add_le_add (norm_sub_le _ _) le_rfl)) ht.le).trans ?_
  have h₁ : ‖⟪u,x⟫_ℂ‖ ≤ ‖u‖*‖x‖ := norm_inner_le_norm _ _
  have h₂ : ‖⟪v,M v⟫_ℂ‖ ≤ ‖v‖*‖M v‖ := norm_inner_le_norm _ _
  have h₃ : ‖⟪d,G d⟫_ℂ‖ ≤ ‖d‖*(t*D*‖d‖) :=
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hG (norm_nonneg d))
  linarith only [mul_le_mul_of_nonneg_left h₁ ht.le,mul_le_mul_of_nonneg_left h₂ ht.le,
    mul_le_mul_of_nonneg_left h₃ ht.le,mul_le_mul_of_nonneg_left (hm v) (norm_nonneg v)]

end Born
end Critical.Trajectory.FirstContact
