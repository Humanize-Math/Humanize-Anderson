import PaperAlignment.PowerLensTouch
noncomputable section
namespace Critical.Tangent.FreeSum
open PAM4D FixedMass MeasureTheory RealAxis Filter Set Topology
open scoped ENNReal FixedMass InnerProductSpace ComplexConjugate
local instance lensPriceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000
set_option maxRecDepth 3500
set_option Elab.async false

namespace Lens
variable {n : ℕ} {N θ : ℝ} {v : View n N θ} (ℒ : Lens v)

theorem touch_bound (y : UnitTorus × UnitTorus) (T : UnitTorusOperator) :
    ‖ℒ.touch y T‖ ≤ View.columnMass * ‖T‖ := by
  let H := torusFourierHeat (L:=1) (v.old/16) (by linarith only [v.active])
  have hw := v.positive
  have hc := Weight.column_bound.choose_spec.1
  have hg (x : UnitTorus) : ‖H (ℒ.outgoing x)‖ ≤ Weight.column_bound.choose * v.w^2 := by
    refine ((H.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _)
      (torusFourierMultiplier_norm_le _ _ _))).trans ?_
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity)
    rw [← complexL2_integral_norm_sq]
    refine le_trans (le_of_eq (integral_congr_ae ?_)) ((ℒ.profile_square x).trans_eq ?_)
    · filter_upwards [ℒ.profile_ae x] with u hu
      exact congrArg (fun z : ℂ => ‖z‖^2) hu.symm
    · unfold View.columnMass
      ring
  rw [ℒ.touch_test]
  dsimp only
  rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]
  refine (mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans
    (mul_le_mul (hg y.1) ((T.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hg y.2) (norm_nonneg _))) (norm_nonneg _)
        (by positivity))) (by positivity : 0 ≤ (v.w^2)⁻¹)).trans ?_
  calc
    _ = View.columnMass * ‖T‖ * v.w^2 := by
      unfold View.columnMass
      field_simp
      ring
    _ ≤ _ := mul_le_of_le_one_right (mul_nonneg (sq_nonneg _) (norm_nonneg _)) v.small

end Lens
end Critical.Tangent.FreeSum
end
