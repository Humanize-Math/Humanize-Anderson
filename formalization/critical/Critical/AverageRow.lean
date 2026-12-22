import Critical.AverageAbsorb

/-! Discard the part of the intermediate screening operator outside
a fixed low-dimensional space, before taking the displacement average.
All estimates here are in physical units. -/
noncomputable section
namespace Critical.LocalAverage
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 470000

variable {P R U L K : UnitTorusOperator} {σ D t : ℝ} {a v : ℂ}

private theorem leading (h : R-U = U * (L + v • (1:UnitTorusOperator) +
    a • (P.adjoint*P)) * R) :
    P*R*P.adjoint - K*R*P.adjoint =
      P*U*P.adjoint + (P*U*L-K)*R*P.adjoint +
      v • (P*U*R*P.adjoint) + a • (P*U*P.adjoint*(P*R*P.adjoint)) := by
  have he := congrArg (fun V => P*V*P.adjoint) h
  simp only [mul_add,mul_sub,add_mul,sub_mul,mul_smul_comm,smul_mul_assoc,mul_one,mul_assoc] at he ⊢
  conv_lhs => rw [sub_eq_iff_eq_add.mp he]
  abel

theorem row (hp : ‖P‖ ≤ 1) (hs : 0 < σ)
    (hu : ‖U‖ ≤ D*t) (hr : ‖R‖ ≤ σ⁻¹) (hv : ‖v‖ ≤ σ) (ha : ‖a‖*(D*t) ≤ 1/8)
    (hk : ‖P*U*L-K‖ ≤ t*σ)
    (h : R-U = U * (L + v • (1:UnitTorusOperator) + a • (P.adjoint*P)) * R) :
    ‖P*R*P.adjoint - K*R*P.adjoint‖ ≤ (2*D+1)*t + ‖P*R*P.adjoint‖/8 := by
  have hp' : ‖P.adjoint‖ ≤ 1 := by rwa [ContinuousLinearMap.adjoint.norm_map]
  have front : ‖P*U‖ ≤ D*t :=
    (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hp).trans hu)
  have last (V : UnitTorusOperator) : ‖V*P.adjoint‖ ≤ ‖V‖ :=
    (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hp')
  have tail (V : UnitTorusOperator) : ‖V*R*P.adjoint‖ ≤ ‖V‖*σ⁻¹ :=
    (last _).trans ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hr (norm_nonneg _)))
  have hb : ‖(P*U*L-K)*R*P.adjoint‖ ≤ t := (tail _).trans
    ((mul_le_mul_of_nonneg_right hk (inv_nonneg.mpr hs.le)).trans_eq (by field_simp))
  have hi : ‖v • (P*U*R*P.adjoint)‖ ≤ D*t := by
    refine (norm_smul_le _ _).trans ((mul_le_mul hv
      ((tail _).trans (mul_le_mul_of_nonneg_right front (inv_nonneg.mpr hs.le)))
        (norm_nonneg _) hs.le).trans_eq ?_)
    field_simp
  have ha' : ‖a • (P*U*P.adjoint*(P*R*P.adjoint))‖ ≤ ‖P*R*P.adjoint‖/8 := by
    refine (norm_smul_le _ _).trans ((mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right ((last _).trans front) (norm_nonneg _))) (norm_nonneg _)).trans ?_)
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans_eq (by ring)
  rw [leading h]
  refine (norm_add_le _ _).trans (add_le_add ?_ ha')
  refine (norm_add_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add ((last _).trans front) hb)) hi).trans_eq ?_)
  ring

end Critical.LocalAverage
