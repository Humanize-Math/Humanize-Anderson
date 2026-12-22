import Critical.AverageColumn

/-! Approximate the intermediate product P U L. The reference
resolvent U stays fixed throughout the displacement interval. -/
noncomputable section
namespace Critical.LocalAverage
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 470000

variable {P U L X V : UnitTorusOperator} {t D E ε : ℝ}

private theorem decompose (ht : 0 < t) (P U L X V : UnitTorusOperator) :
    P*U*L - (t⁻¹ • (P*U))*V =
      P*U*(1-X)*L + (t⁻¹ • (P*U))*(X*(t • L)-V) := by
  rw [mul_sub,mul_one,sub_mul,mul_sub,mul_smul_comm,mul_smul_comm,smul_mul_assoc,smul_mul_assoc,
    smul_inv_smul₀ ht.ne',← mul_assoc]
  abel

theorem truncate (ht : 0 < t) (hp : ‖P‖ ≤ 1) (hu : ‖U‖ ≤ D*t)
    (hl : ‖L‖ ≤ t⁻¹) (hx : ‖P*U*(1-X)‖ ≤ E*t)
    (hv : ‖X*(t • L)-V‖ ≤ ε) :
    ‖P*U*L - (t⁻¹ • (P*U))*V‖ ≤ E + D*ε := by
  have hh : ‖t⁻¹ • (P*U)‖ ≤ D := by
    rw [← Complex.coe_smul,norm_smul,Complex.norm_real,Real.norm_of_nonneg (inv_nonneg.mpr ht.le),inv_mul_le_iff₀ ht,mul_comm]
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hp).trans hu)
  rw [decompose ht]
  refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_mul_le _ _).trans
    (mul_le_mul hh hv (norm_nonneg _) ((norm_nonneg _).trans hh))))
  exact (norm_mul_le _ _).trans ((mul_le_mul hx hl (norm_nonneg _)
    ((norm_nonneg _).trans hx)).trans_eq (by field_simp))

theorem fee (D B c : ℝ) (hb : 0 ≤ B) (hc : 0 < c) :
    ∀ᶠ n : ℝ in atTop, B*Real.exp (-c*n^2) + D*Real.exp (-6*n) ≤ Real.exp (-5*n) := by
  filter_upwards [eventually_ge_atTop (6/c),eventually_ge_atTop (B+D),
    eventually_ge_atTop (0:ℝ)] with n hn hn' hn₀
  have he : Real.exp (-c*n^2) ≤ Real.exp (-6*n) :=
    Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp hn) hn₀])
  refine (add_le_add (mul_le_mul_of_nonneg_left he hb) le_rfl).trans ?_
  rw [← add_mul]
  have hh : B+D ≤ Real.exp n := by linarith only [hn',Real.add_one_le_exp n]
  exact (mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le).trans_eq
    (by rw [← Real.exp_add,show n + -6*n = -5*n by ring])

end Critical.LocalAverage
