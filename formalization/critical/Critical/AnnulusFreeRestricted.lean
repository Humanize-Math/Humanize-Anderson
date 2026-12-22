import Critical.AnnulusFreeLocal

/-! A fixed contraction into a local Hilbert space sees only those
primitives and cell vectors whose supports meet its observation set. -/
noncomputable section
namespace Critical.Tangent.FreeSum
open MeasureTheory
open scoped ENNReal
set_option maxHeartbeats 450000

variable {E T Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup T] [NormedSpace ℝ T] {n L : ℕ} [NeZero n]
    (hm : 4*L ≤ n) (Y Z : Cell n → Ω → ℝ)
    (h : Cell n → E) (P : Cell n → Ω → E)
    {A : E →L[ℝ] T} {I : Finset (Cell n)}

theorem whirl_local (d₀ : ℝ) (z : Ω) (hs : ∀ i ∉ I, A (h i) = 0 ∧ A (P i z) = 0) :
    A (whirl hm Y Z h P d₀ z) =
    d₀⁻¹ • ∑ i ∈ I, (shell hm Z i z • A (P i z) - shell hm Y i z • A (h i)) := by
  simp only [whirl,map_smul,map_sum,map_sub,smul_sub]
  congr 1
  simp only [Finset.sum_sub_distrib]
  conv_lhs =>
    rhs
    rw [Finset.sum_comm]
  congr 1
  · have he (i : Cell n) : (∑ j, p hm i j • Z j z • A (P i z)) =
        shell hm Z i z • A (P i z) := by
      simp only [shell,linear,Finset.sum_smul,mul_smul]
    simp_rw [he]
    symm
    exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by rw [(hs i hi).2,smul_zero]
  · have he (i : Cell n) : (∑ j, p hm j i • Y j z • A (h i)) =
        shell hm Y i z • A (h i) := by
      simp only [shell,linear,Finset.sum_smul,mul_smul]
      exact Finset.sum_congr rfl fun j _ => by rw [p_comm hm j i]
    simp_rw [he]
    symm
    exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by rw [(hs i hi).1,smul_zero]

def localEnvelope (hm : 4*L ≤ n) (Y Z : Cell n → Ω → ℝ) (P : Cell n → Ω → E)
    (I : Finset (Cell n)) (d₀ : ℝ) (z : Ω) :=
  |d₀⁻¹| * ∑ i ∈ I, (‖P i z‖ * |shell hm Z i z| + |shell hm Y i z|)

theorem whirl_norm (d₀ : ℝ) (z : Ω) (ha : ‖A‖ ≤ 1) (hu : ∀ i, ‖h i‖ ≤ 1)
    (hs : ∀ i ∉ I, A (h i) = 0 ∧ A (P i z) = 0) :
    ‖A (whirl hm Y Z h P d₀ z)‖ ≤ localEnvelope hm Y Z P I d₀ z := by
  have he (x : E) : ‖A x‖ ≤ ‖x‖ := (A.le_of_opNorm_le ha x).trans (one_mul _).le
  rw [whirl_local hm Y Z h P d₀ z hs,norm_smul,Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply (norm_sum_le _ _).trans
  refine Finset.sum_le_sum fun i _ => (norm_sub_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,mul_comm ‖P i z‖]
  exact add_le_add (mul_le_mul_of_nonneg_left (he _) (abs_nonneg _))
    (mul_le_of_le_one_right (abs_nonneg _) ((he _).trans (hu _)))

end Critical.Tangent.FreeSum
