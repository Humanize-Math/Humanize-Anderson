import PaperAlignment.FiniteBubble

/-! The inverse quadratic form of an elliptic heat kernel. -/
noncomputable section
namespace Critical.TwoLoop.Return.FinitePart
open Filter MeasureTheory Set PAM4D FixedMass Modes
open scoped Topology Matrix
set_option maxHeartbeats 550000
local notation "X" => Coordinates 4
variable (m : UnitTorusMollifier) {t : ℝ} {Q : Entries}

def dualRadius (Q : Entries) (x : X) := Real.sqrt (matrixForm (tensor Q)⁻¹ x)

theorem dual_factor (hQ : Q ∈ interior) :
    ∃ B : KineticMatrix, tensor Q = B.transpose * B ∧
      Real.sqrt (tensor Q).det = |B.det| ∧ IsUnit B.det := by
  obtain ⟨B,hB⟩ := Quadrature.gram (G := tensor Q)
    (fun i j => (tensor_cube hQ i j).trans (by norm_num)) (tensor_symm Q)
  have he : Real.sqrt (tensor Q).det = |B.det| := by
    rw [hB,Matrix.det_mul,Matrix.det_transpose,← sq,Real.sqrt_sq_eq_abs]
  exact ⟨B,hB,he,isUnit_iff_ne_zero.mpr (abs_pos.mp (he ▸ tensor_positive hQ))⟩

theorem dual_radius_square {B : KineticMatrix} (hB : tensor Q = B.transpose * B) (x : X) :
    dualRadius Q x ^ 2 = squareSum ((B⁻¹).transpose *ᵥ x) := by
  unfold dualRadius
  rw [hB,Matrix.mul_inv_rev,← Matrix.transpose_nonsing_inv,
    show B⁻¹ * (B⁻¹).transpose = ((B⁻¹).transpose).transpose * (B⁻¹).transpose by
      rw [Matrix.transpose_transpose],Quadrature.gram_form,
    Real.sq_sqrt (squareSum_nonneg _)]

theorem dual_pos (hQ : Q ∈ interior) {x : X} (hx : x ≠ 0) : 0 < dualRadius Q x := by
  obtain ⟨B,hB,_,hu⟩ := dual_factor hQ
  have hn : ((B⁻¹).transpose *ᵥ x) ≠ 0 := by
    intro he
    apply hx
    have hh := congrArg (fun v => B.transpose *ᵥ v) he
    simpa only [Matrix.mulVec_zero,Matrix.mulVec_mulVec,← Matrix.transpose_mul,
      Matrix.nonsing_inv_mul _ hu,Matrix.transpose_one,Matrix.one_mulVec] using hh
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  have hp : 0 < dualRadius Q x ^ 2 := by
    rw [dual_radius_square hB]
    exact Finset.sum_pos' (fun k _ => sq_nonneg _) ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero hi⟩
  exact lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm (ne_of_apply_ne (· ^ 2)
    (by simpa using hp.ne')))

theorem dual_cont (Q : Entries) : Continuous (dualRadius Q) := by
  unfold dualRadius matrixForm
  fun_prop

theorem dual_character {B : KineticMatrix} (hu : IsUnit B.det) (p x : X) :
    spatialCharacter (B *ᵥ p) ((B⁻¹).transpose *ᵥ x) = spatialCharacter p x := by
  have he : (B *ᵥ p) ⬝ᵥ ((B⁻¹).transpose *ᵥ x) = p ⬝ᵥ x := by
    rw [Matrix.dotProduct_mulVec,Matrix.vecMul_transpose,Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ hu,Matrix.one_mulVec]
  unfold spatialCharacter
  congr 2
  simp only [← Complex.ofReal_sum]
  exact congrArg Complex.ofReal he

end Critical.TwoLoop.Return.FinitePart
end
