import PaperAlignment.CrudeAperture

/-! Cost of a variable separation distance. -/
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Board
open PAM4D FixedMass MeasureTheory
open scoped FixedMass NNReal
local instance crudeSeparationCostFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

theorem separation_exp {A c γ u H : ℝ} (ha : 16384 ≤ A) (hh : 0 ≤ H) :
    4096*(Real.exp A^21)^11*Real.sqrt (Real.exp (-(γ*(u/2))))*(4*(Real.exp (c*A)*H)) ≤
      Real.exp ((c+232)*A-γ/4*u)*H := by
  have he : 4096*4 ≤ Real.exp A := by linarith only [ha,Real.add_one_le_exp A]
  rw [show 4096*(Real.exp A^21)^11*Real.sqrt (Real.exp (-(γ*(u/2))))*(4*(Real.exp (c*A)*H)) =
      (4096*4)*((Real.exp A^21)^11*Real.sqrt (Real.exp (-(γ*(u/2))))*Real.exp (c*A))*H by ring]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he (by positivity)) hh).trans_eq ?_
  rw [←pow_mul,←Real.exp_nat_mul,Real.sqrt_eq_rpow,←Real.exp_mul,←Real.exp_add,
    ←Real.exp_add,←Real.exp_add]
  push_cast
  ring_nf

theorem torus_pair_dist (x : UnitTorus × UnitTorus) : dist x.1 x.2 ≤ 1 := by
  apply (dist_pi_le_iff zero_le_one).2
  intro i
  rw [dist_eq_norm]
  have h := AddCircle.norm_le_half_period 1 (x := x.1 i - x.2 i) one_ne_zero
  rw [abs_one] at h
  exact h.trans (by norm_num)

end Critical.Shield.Method.Vary.Gauge.Board
