import Critical.SeedPaint

/-! A weighted Hilbert–Schmidt product estimate. This makes the
trace norm error of one insertion small by approximating just one
localized heat factor. -/
noncomputable section
namespace Critical.Cube
open PAM4D FixedMass MeasureTheory ShortTest Modes Seed Readout Filter
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 440000

abbrev basis := torusOperatorFourierBasis 1

variable {T S : UnitTorusOperator} {B D : ℝ}

theorem scale (h : ColumnBound basis T B) (a : ℝ) :
    ColumnBound basis (a • T) (a^2 * B) := by
  intro s
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (h s) (sq_nonneg a))
  simp only [Finset.mul_sum,ContinuousLinearMap.smul_apply,norm_smul,mul_pow,Real.norm_eq_abs,
    sq_abs]

theorem product (h : ColumnBound basis T B) (k : ColumnBound basis S D)
    {a : ℝ} (ha : 0 < a) :
    NuclearTail (T.adjoint * S) ((a^2*B + a⁻¹^2*D)/2) 0 := by
  have hh := (scale h a).product (scale k a⁻¹)
  rw [← Complex.coe_smul,map_smulₛₗ,Complex.conj_ofReal,Complex.coe_smul,
    smul_mul_assoc,mul_smul_comm,smul_inv_smul₀ ha.ne'] at hh
  exact hh

theorem sub (h : ColumnBound basis T B) (k : ColumnBound basis S D) :
    ColumnBound basis (T-S) (2*B + 2*D) := by
  intro s
  apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left (h s) (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left (k s) (by norm_num : (0:ℝ) ≤ 2)))
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [ContinuousLinearMap.sub_apply]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans ?_
  linarith only [sq_nonneg (‖T (basis i)‖ - ‖S (basis i)‖)]

end Critical.Cube
