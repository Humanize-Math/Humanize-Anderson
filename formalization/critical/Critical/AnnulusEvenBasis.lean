import Critical.AnnulusEvenGrowth

noncomputable section
namespace Critical.Tangent.Even
open Filter MeasureTheory ProbabilityTheory Set
set_option maxHeartbeats 175000

variable {α H G : Type*} [NormedAddCommGroup H] [NormedAddCommGroup G]
  [NormedSpace ℝ H] [NormedSpace ℝ G] [FiniteDimensional ℝ H] {I : Type*} [Fintype I]

def listPrice (b : Basis I ℝ H) :=
  ∑ i, ‖(b.coord i).toContinuousLinearMap‖ * ‖b i‖

theorem listPrice_nn (b : Basis I ℝ H) : 0 ≤ listPrice b :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)

theorem basis_price (b : Basis I ℝ H) (D : H → α → G) (z : α) (v : H)
    {C : ℝ} (h : ∀ u, ‖D u z‖ ≤ ‖u‖*C) :
    ‖onBasis b D z v‖ ≤ listPrice b * ‖v‖ * C := by
  have he : onBasis b D z v = ∑ i, b.repr v i • D (b i) z := by
    calc
      _ = onBasis b D z (∑ i, b.repr v i • b i) := by rw [b.sum_repr]
      _ = _ := by
        have hu (i : I) : onBasis b D z (b i) = D (b i) z := by
          unfold onBasis
          rw [Basis.constr_basis]
        simp only [map_sum,map_smul,hu]
  rw [he,listPrice,Finset.sum_mul,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul]
  have hi : ‖b.repr v i‖ ≤ ‖(b.coord i).toContinuousLinearMap‖*‖v‖ :=
    (b.coord i).toContinuousLinearMap.le_opNorm v
  exact (mul_le_mul hi (h _) (norm_nonneg _) (by positivity)).trans_eq (by ring)

end Critical.Tangent.Even
