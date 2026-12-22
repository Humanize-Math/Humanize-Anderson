import Critical.AnnulusFreeWeights
import FixedMass.PhysicalKernelCellPairing

/-! A finite sampling inequality for a family of heat vectors can be
proved by bounding the absolute row sums of its Gram matrix. -/
noncomputable section
namespace Critical.Tangent.FreeSum.Weight
open PAM4D FixedMass MeasureTheory
open scoped ENNReal FixedMass InnerProductSpace ComplexConjugate
local instance annularGramFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 440000

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem synthesis (v : ι → E) {M : ℝ} (h : ∀ i, ∑ j, ‖⟪v i,v j⟫_ℂ‖ ≤ M)
    (c : ι → ℂ) : ‖∑ i, c i • v i‖ ^ 2 ≤ M * ∑ i, ‖c i‖^2 := by
  let r (i j : ι) := ‖c i‖^2 * ‖⟪v i,v j⟫_ℂ‖
  have he (i j : ι) : ‖⟪c i • v i, c j • v j⟫_ℂ‖ ≤ (r i j + r j i)/2 := by
    unfold r
    rw [inner_smul_left,inner_smul_right,norm_mul,norm_mul,RCLike.norm_conj,
      ← inner_conj_symm (v i) (v j),RCLike.norm_conj]
    linarith only [mul_nonneg (sq_nonneg (‖c i‖ - ‖c j‖)) (norm_nonneg ⟪v j,v i⟫_ℂ)]
  have hs : ∑ i, ∑ j, r i j ≤ M*∑ i, ‖c i‖^2 := by
    rw [mul_comm,Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => by
      rw [show (∑ j, r i j) = ‖c i‖^2 * ∑ j, ‖⟪v i,v j⟫_ℂ‖ from (Finset.mul_sum _ _ _).symm]
      exact mul_le_mul_of_nonneg_left (h i) (sq_nonneg _)
  have heq : ‖∑ i, c i • v i‖ ^ 2 = ‖⟪∑ i, c i • v i,∑ i, c i • v i⟫_ℂ‖ := by
    rw [inner_self_eq_norm_sq_to_K, norm_pow,RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
  rw [heq,sum_inner]
  simp_rw [inner_sum]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => he i j)).trans ?_)
  simp only [← Finset.sum_div,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => r j i)]
  linarith

theorem analysis (v : ι → E) {M : ℝ} (h : ∀ i, ∑ j, ‖⟪v i,v j⟫_ℂ‖ ≤ M)
    (hm : 0 ≤ M) (f : E) : (∑ i, ‖⟪v i,f⟫_ℂ‖^2) ≤ M * ‖f‖^2 := by
  let c (i : ι) := ⟪v i,f⟫_ℂ
  let S := ∑ i, ‖c i‖^2
  have hs : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have he : ⟪∑ i, c i • v i,f⟫_ℂ = (S:ℂ) := by
    rw [sum_inner]
    unfold S
    push_cast
    apply Finset.sum_congr rfl
    intro i _
    rw [inner_smul_left,mul_comm]
    rw [← Complex.ofReal_pow,← Complex.normSq_eq_norm_sq]
    exact Complex.mul_conj (c i)
  by_cases hp : 0 < S
  · have hh := norm_inner_le_norm (𝕜 := ℂ) (∑ i, c i • v i) f
    rw [he,Complex.norm_real,Real.norm_of_nonneg hs] at hh
    apply le_of_mul_le_mul_left _ hp
    refine le_trans (show S*S ≤ (‖∑ i, c i • v i‖*‖f‖)^2 from by
      rw [← sq]; exact pow_le_pow_left₀ hs hh 2) ?_
    rw [mul_pow,mul_left_comm S,← mul_assoc M]
    exact mul_le_mul_of_nonneg_right (synthesis v h c) (sq_nonneg _)
  · exact (le_of_not_gt hp).trans (by positivity)

end Critical.Tangent.FreeSum.Weight
