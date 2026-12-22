import PaperAlignment.FiniteRegular
import Critical.LoopDet
import Critical.FastReading

/-! The symmetric part gives an extension to all sixteen real matrix entries. -/
noncomputable section
namespace Critical.TwoLoop.Return.FinitePart
open Filter MeasureTheory Set Metric PAM4D FixedMass Modes
open scoped Topology ContDiff
set_option maxHeartbeats 650000
local notation "X" => Coordinates 4
local notation "P" => ℝ × X

variable (m : UnitTorusMollifier) {T t : ℝ} {Q : Entries}

def interior : Set Entries := ball origin (1/32)
def tensor (Q : Entries) : KineticMatrix := Matrix.of fun i j => (Q i j + Q j i)/2

theorem interior_open : IsOpen interior := isOpen_ball
theorem origin_mem : origin ∈ interior := mem_ball_self (by norm_num)
theorem interior_cube : interior ⊆ cube := ball_subset_ball (by norm_num)

theorem tensor_symm (Q : Entries) (i j : Fin 4) : tensor Q i j = tensor Q j i := by
  simp only [tensor,Matrix.of_apply,add_comm]

theorem tensor_eq (hQ : ∀ i j, Q i j = Q j i) : tensor Q = Matrix.of Q := by
  ext i j
  simp only [tensor,Matrix.of_apply]
  linarith only [hQ i j]

theorem tensor_cube (h : Q ∈ interior) : matrixCube (tensor Q) (1/32) := by
  change dist Q origin < 1/32 at h
  rw [dist_eq_norm] at h
  have hh (i j : Fin 4) : |Q i j - (1:KineticMatrix) i j| ≤ 1/32 := by
    rw [← Real.norm_eq_abs]
    exact ((norm_le_pi_norm ((Q-origin) i) j).trans (norm_le_pi_norm (Q-origin) i)).trans h.le
  intro i j
  have he : (1:KineticMatrix) j i = (1:KineticMatrix) i j := by
    simp [Matrix.one_apply,eq_comm]
  have hi := hh j i
  rw [he] at hi
  simp only [tensor,Matrix.of_apply,abs_le]
  constructor <;> linarith only [abs_le.mp (hh i j),abs_le.mp hi]

theorem tensor_positive (h : Q ∈ interior) : 0 < Real.sqrt (tensor Q).det := by
  have he := det_control (by norm_num) le_rfl (tensor_cube h)
  linarith only [abs_le.mp he]

theorem tensor_form (Q : Entries) (p : X) :
    matrixForm (tensor Q) p = matrixForm (Matrix.of Q) p := by
  have he : (∑ i, ∑ j, Q j i * p i * p j) = ∑ i, ∑ j, Q i j * p i * p j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  simp only [matrixForm,tensor,Matrix.of_apply,div_mul_eq_mul_div,add_mul,← Finset.sum_div,
    Finset.sum_add_distrib,he]
  ring

def lead (Q : Entries) := Real.pi^2 / Real.sqrt (tensor Q).det

theorem gaussian (hQ : Q ∈ interior) (ht : 0 < t) :
    Integrable (fun p : X => Real.exp (-t*matrixForm (Matrix.of Q) p)) ∧
    (∫ p : X, Real.exp (-t*matrixForm (Matrix.of Q) p)) = lead Q / t^2 := by
  have hc : matrixCube (tensor Q) (1/8) := fun i j => (tensor_cube hQ i j).trans (by norm_num)
  simp_rw [← tensor_form]
  refine ⟨Quadrature.integrable (tensor_positive hQ) hc (tensor_symm Q) ht,?_⟩
  rw [Quadrature.calibrated (tensor_positive hQ) hc (tensor_symm Q) ht,div_pow,lead,div_right_comm]

theorem lead_smooth : ContDiffOn ℝ ∞ lead interior := by
  intro x hx
  have hs : ContDiffAt ℝ ∞ (fun Q => (tensor Q).det) x := by
    have he (i j : Fin 4) : ContDiffAt ℝ ∞ (fun Q => tensor Q i j) x := by
      exact (((entry i j).contDiff.contDiffAt.add (entry j i).contDiff.contDiffAt).div_const 2)
    simp_rw [Matrix.det_apply',Fin.prod_univ_four]
    apply ContDiffAt.sum
    intro i _
    exact contDiffAt_const.mul ((((he _ _).mul (he _ _)).mul (he _ _)).mul (he _ _))
  have hp := tensor_positive hx
  exact (contDiffAt_const.div (hs.sqrt (Real.sqrt_pos.mp hp).ne') hp.ne').contDiffWithinAt

end Critical.TwoLoop.Return.FinitePart
