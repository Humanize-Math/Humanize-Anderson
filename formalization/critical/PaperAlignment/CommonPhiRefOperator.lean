import PaperAlignment.CommonPhiRefDensity

noncomputable section
namespace Critical.Shield.Prescribed.Phi
open PAM4D FixedMass MeasureTheory Modes Seed Filter Set Topology
open ProbabilityTheory
open scoped FixedMass NNReal InnerProductSpace ComplexConjugate
local instance commonPhiRefOperatorFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 800000

variable {G H : KineticMatrix} {σ t n ε : ℝ}

theorem operator_ref (hG : matrixCube G (1/8)) (hH : matrixCube H (1/8))
    (ht : 0 < t) (hn : 0 < n) (he : 0 ≤ ε) (he' : ∀ i j, |G i j - H i j| ≤ ε) :
    ‖operator hG ht hn - operator hH ht hn‖ ≤ densityRate (t/n^2) * ε := by
  let f := fun k => coefficient hG ht hn k - coefficient hH ht hn k
  have hh : ∀ k, ‖f k‖ ≤ densityRate (t/n^2) * ε := coefficient_ref hG hH ht hn he he'
  have hc := mul_nonneg (densityRate_nonneg (t/n^2)) he
  have heq : operator hG ht hn - operator hH ht hn = torusFourierMultiplier f hc hh := by
    ext u : 1
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    simp only [operator,ContinuousLinearMap.sub_apply,map_sub,lp.coeFn_sub,Pi.sub_apply,
      torusFourierMultiplier_repr,f,sub_mul]
  rw [heq]
  exact torusFourierMultiplier_norm_le _ _ _

theorem correction_ref {A B M : UnitTorusOperator} (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1)
    (hM : ‖M‖ ≤ 1) (C t : ℝ) :
    ‖Screen.correction C t A M - Screen.correction C t B M‖ ≤ |C/t| * (2*‖A-B‖) := by
  rw [Screen.correction,Screen.correction,← smul_sub,norm_smul,Complex.norm_real,Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have he : A.adjoint * M * A - B.adjoint * M * B =
      (A-B).adjoint * M * A + B.adjoint * M * (A-B) := by
    rw [map_sub,sub_mul,sub_mul,mul_sub]
    abel
  rw [he,two_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hA).trans
      ((norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hM).trans_eq
        (ContinuousLinearMap.adjoint.norm_map _))))
  exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _)
    ((norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hM).trans
      ((ContinuousLinearMap.adjoint.norm_map B).le.trans hB))))

end Critical.Shield.Prescribed.Phi
