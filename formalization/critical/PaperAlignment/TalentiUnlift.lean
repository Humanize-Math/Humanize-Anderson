import PaperAlignment.TalentiLift

/-! The physical Euclidean L² isometry induced by x = Bᵀ y. -/
noncomputable section
namespace Critical.Modes.Anisotropic
open PAM4D FixedMass MeasureTheory Matrix Filter
open Form (H V grad)
open scoped Matrix ENNReal InnerProductSpace
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 145000
set_option maxRecDepth 3100

variable {B : KineticMatrix} (h : B.det ≠ 0)
local notation "μ" => (volume : Measure X)


theorem row_mul (x : V) (M N : KineticMatrix) (i : Fin 4) :
    (∑ j, M i j • row x (N j)) = row x ((M*N) i) := by
  simp only [row,Finset.smul_sum,smul_smul,Matrix.mul_apply,Finset.sum_smul]
  exact Finset.sum_comm

theorem row_one (x : V) (i : Fin 4) : row x ((1:KineticMatrix) i) = grad i x := by
  simp [row,Matrix.one_apply,ite_smul]

theorem lift_grad_back (x : V) (i : Fin 4) :
    grad i (lift h (lift (inv_det h) x)) = grad i x := by
  rw [grad_lift,row]
  simp_rw [grad_lift,← map_smul,← map_sum]
  rw [row_mul,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h),row_one]
  exact pull_right h _

theorem lift_back (x : V) : lift h (lift (inv_det h) x) = x := by
  apply Subtype.ext
  ext i : 1
  cases i with
  | none => exact pull_right h (Form.value x)
  | some i => exact lift_grad_back h x i

theorem unlift (x : V) : lift (inv_det h) (lift h x) = x := by
  apply Subtype.ext
  ext i : 1
  cases i with
  | none => exact pull_left h (Form.value x)
  | some i =>
    change grad i (lift (inv_det h) (lift h x)) = grad i x
    rw [grad_lift,row]
    simp_rw [grad_lift,← map_smul,← map_sum]
    rw [row_mul,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h),row_one]
    exact pull_left h _

end Critical.Modes.Anisotropic
