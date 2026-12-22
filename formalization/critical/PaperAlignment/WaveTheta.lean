import PaperAlignment.WaveProbe
import PaperAlignment.WaveBasic

/-! A concrete, common estimator. We clip the square root of the determinant
instead of projecting the whole matrix. On a neighbourhood of I the two
formulas agree. -/
noncomputable section
namespace Critical.Waves
open PAM4D FixedMass MeasureTheory Readout Filter Topology
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000

def momentum {n : ℕ} (p : WaveIndex n) : Grid 4 := fun i => (p i).val + (1:ℤ)

def variance (j k : ℕ) (x : Fourier) :=
  estimate (n := 2^k) (fun p => offDiag j k (momentum p) x)

theorem variance_continuous (j k : ℕ) : Continuous (variance j k) :=
  estimate_continuous.comp (continuous_pi fun _ => offDiag_continuous j k _)

theorem variance_pos (j k : ℕ) (x : Fourier) : 0 < variance j k x := by
  apply lt_of_lt_of_le _ (le_max_left _ _)
  positivity

def axis (i : Fin 4) : Grid 4 := fun j => if i = j then 1 else 0

def reconstruct (d : Grid 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i l =>
    if i = l then 1 + d (axis i) / (2*Real.pi)^2
    else (d (axis i + axis l) - d (axis i) - d (axis l)) / (2*(2*Real.pi)^2)

theorem reconstruct_continuous : Continuous reconstruct := by
  apply continuous_matrix
  intro i l
  simp only [reconstruct,Matrix.of_apply]
  split <;> fun_prop

theorem reconstruct_symmetric (d : Grid 4 → ℝ) (i l : Fin 4) :
    reconstruct d i l = reconstruct d l i := by
  by_cases h : i = l
  · rw [h]
  simp only [reconstruct,Matrix.of_apply,if_neg h,if_neg (Ne.symm h),add_comm (axis i) (axis l)]
  ring

def tensor (j k : ℕ) (x : Fourier) :=
  reconstruct fun p => diag j k 0 x - diag j k p x

def density (j k : ℕ) (x : Fourier) :=
  max (1/2 : ℝ) (min 2 (Real.sqrt (tensor j k x).det))

theorem density_continuous (j k : ℕ) : Continuous (density j k) := by
  have ht : Continuous (tensor j k) :=
    reconstruct_continuous.comp (continuous_pi fun p =>
      (diag_continuous j k 0).sub (diag_continuous j k p))
  exact continuous_const.max (continuous_const.min ht.matrix_det.sqrt)

def reciprocal (j k : ℕ) (x : Fourier) :=
  (2*Real.pi^2) * density j k x / variance j k x

theorem reciprocal_pos (j k : ℕ) (x : Fourier) : 0 < reciprocal j k x :=
  div_pos (mul_pos (by positivity) (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2)
    (le_max_left _ _))) (variance_pos _ _ _)

def clock (y : ℝ) := y - 21/32 * Real.log y
def theta (j k : ℕ) (x : Fourier) :=
  clock (reciprocal j k x) - 2*Single.beta j * scale k

theorem theta_continuous (j k : ℕ) : Continuous (theta j k) := by
  have h : Continuous (reciprocal j k) :=
    (continuous_const.mul (density_continuous j k)).div (variance_continuous j k)
      (fun x => (variance_pos j k x).ne')
  exact (h.sub (continuous_const.mul (h.log (fun x => (reciprocal_pos j k x).ne')))).sub
    continuous_const

end Critical.Waves
