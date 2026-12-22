import PaperAlignment.ShapeSegment
import PaperAlignment.RealFiniteGram

/-! Part II (angular). A direction of total mass zero can alter individual
kinetic entries, but its contraction against the inverse matrix vanishes. -/
noncomputable section
namespace Critical.TwoLoop.Return.FinitePart
open Filter MeasureTheory Set Metric PAM4D FixedMass Modes
open scoped Topology ContDiff ComplexConjugate
set_option maxHeartbeats 1400000
local notation "X" => Coordinates 4
variable (m n : UnitTorusMollifier) {t : ℝ} {Q : Entries}

open scoped Matrix

theorem dual_elliptic (hQ : Q ∈ interior) (x : X) :
    squareSum x/2 ≤ matrixForm (tensor Q)⁻¹ x := by
  obtain ⟨B,hB,_,hu⟩ := dual_factor hQ
  let y := B *ᵥ x
  let z := (B⁻¹).transpose *ᵥ x
  have he : y ⬝ᵥ z = x ⬝ᵥ x := by
    unfold y z
    rw [Matrix.dotProduct_mulVec,Matrix.vecMul_transpose,Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ hu,Matrix.one_mulVec]
  have hi : 2 * (y ⬝ᵥ z) ≤ squareSum y + squareSum z := by
    rw [dotProduct,squareSum,squareSum,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun i _ => by nlinarith [sq_nonneg (y i-z i)])
  have hu' : matrixCube (tensor Q) (1/8) := fun i j =>
    (tensor_cube hQ i j).trans (by norm_num)
  have hc := (hu'.elliptic x).2
  rw [hB,Quadrature.gram_form] at hc
  change squareSum y ≤ _ at hc
  rw [he,show x ⬝ᵥ x = squareSum x by simp only [dotProduct,squareSum,sq]] at hi
  rw [hB,Matrix.mul_inv_rev,← Matrix.transpose_nonsing_inv,
    show B⁻¹ * (B⁻¹).transpose = ((B⁻¹).transpose).transpose * (B⁻¹).transpose by
      rw [Matrix.transpose_transpose],Quadrature.gram_form]
  change _ ≤ squareSum z
  linarith

def direction (m n : UnitTorusMollifier) (h : ℝ) (hh : h ∈ Icc (0:ℝ) 1) (x : X) :=
  2 * convolution (segment m n h hh).φ (drift m n) (ContinuousLinearMap.mul ℝ ℝ) volume x

theorem direction_zero (ht : t ∈ Icc (0:ℝ) 1) :
    Integrable (direction m n t ht) ∧ (∫ x, direction m n t ht x) = 0 := by
  have hs := density_int (segment m n t ht)
  have hd := (drift_zero m n).1
  refine ⟨(hs.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hd).const_mul _,?_⟩
  unfold direction
  rw [integral_const_mul,integral_convolution _ hs hd,(drift_zero m n).2.1]
  simp

def ratioEntry (Q : Entries) (i j : Fin 4) (x : X) :=
  x i*x j/matrixForm (tensor Q)⁻¹ x

theorem ratio_le (hQ : Q ∈ interior) (i j : Fin 4) (x : X) : |ratioEntry Q i j x| ≤ 2 := by
  by_cases hx : x = 0
  · simp [hx,ratioEntry]
  have hp := Real.sqrt_pos.mp (dual_pos hQ hx)
  have hc (i : Fin 4) : (x i)^2 ≤ squareSum x :=
    Finset.single_le_sum (f := fun a => x a ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
  rw [ratioEntry,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  apply abs_le.mpr
  constructor <;> nlinarith [dual_elliptic hQ x,hc i,hc j,sq_nonneg (x i-x j),sq_nonneg (x i+x j)]

theorem ratio_int {f : X → ℝ} (hf : Integrable f) (hQ : Q ∈ interior) (i j : Fin 4) :
    Integrable (fun x => ratioEntry Q i j x * f x) := by
  have hm : Measurable (ratioEntry Q i j) := by
    unfold ratioEntry matrixForm
    fun_prop
  refine (hf.abs.const_mul 2).mono' (hm.aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
  exact .of_forall fun x => by
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_right (ratio_le hQ i j x) (abs_nonneg _)

end Critical.TwoLoop.Return.FinitePart
