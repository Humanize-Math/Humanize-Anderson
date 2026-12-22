import PaperAlignment.PaperParameters
import PaperAlignment.TalentiProfile
import Critical.ClockProfileDet
import Critical.LoopDet
import Critical.StripGauge

/-! Working parameters in the fixed kinetic cube of the manuscript. -/
noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open Trajectory.FirstContact Trajectory.Body Method.Vary
open scoped FixedMass NNReal InnerProductSpace Matrix
set_option maxHeartbeats 890000
set_option maxRecDepth 3200

namespace Working
variable {β L J c g q x₀ r : ℝ} {M D : KineticMatrix}

def offset (L q : ℝ) (M : KineticMatrix) := yPaper M q / L - 1

theorem offset_eq : offset L q M = (2*Real.pi^2/q)*Real.sqrt M.det/L-1 := by
  simp only [offset,yPaper,dPaper,div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

theorem small_cube (hM : matrixCube M (1/128)) : matrixCube M (1/8) :=
  fun i j => (hM i j).trans (by norm_num)

theorem det_band (hM : matrixCube M (1/128)) :
    7/8 < Real.sqrt M.det ∧ Real.sqrt M.det < 9/8 := by
  have hh := TwoLoop.Return.det_control (by norm_num) (by norm_num) hM
  constructor <;> linarith only [abs_le.mp hh]

theorem change_offset (hM : matrixCube M (1/128))
    (hD : ∀ i j, |D i j - M i j| ≤ r) (hr : r ≤ 1/64)
    (hx : |offset L q M| ≤ 1/4) :
    |offset L q D - offset L q M| ≤ 24*r := by
  have hp := lt_trans (by norm_num : (0:ℝ) < 7/8) (det_band hM).1
  have hd := (TwoLoop.Physical.determinant_bound (Z := D-M) hp (small_cube hM) hD hr).2
  rw [show M+(D-M) = D by abel,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)] at hd
  have hz : |Real.sqrt D.det / Real.sqrt M.det - 1| ≤ 18*r := by linarith only [hd]
  have hu : |offset L q M + 1| ≤ 5/4 := by
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp hx]
  have he : offset L q D - offset L q M =
      (offset L q M+1)*(Real.sqrt D.det / Real.sqrt M.det - 1) := by
    rw [offset_eq,offset_eq]
    rw [sub_add_cancel,mul_sub,mul_one]
    have h₁ := div_mul_cancel₀ (Real.sqrt D.det) hp.ne'
    calc
      _ = 2*Real.pi^2/q * (Real.sqrt D.det / Real.sqrt M.det * Real.sqrt M.det) / L -
            2*Real.pi^2/q * Real.sqrt M.det / L := by rw [h₁]; ring
      _ = _ := by ring
  rw [he,abs_mul]
  exact (mul_le_mul hu hz (abs_nonneg _) (by norm_num)).trans
    (by linarith only [(abs_nonneg _).trans (hD 0 0)])

end Working
end Critical.Shield.Prescribed
