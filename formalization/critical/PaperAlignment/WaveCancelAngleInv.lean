import PaperAlignment.ShapeTrace

/-! Uniform first derivatives of the inverse metric and of the volume
factor on the closed kinetic neighbourhood. -/
noncomputable section
namespace Critical.TwoLoop.Return.FinitePart
open Filter MeasureTheory Set Metric PAM4D FixedMass Modes
open scoped Topology ContDiff ComplexConjugate Matrix
set_option maxHeartbeats 850000
local notation "X" => Coordinates 4
variable (m n : UnitTorusMollifier) {t : ℝ} {Q : Entries} {f : X → ℝ} {B : ℝ}

def dualTable (Q : Entries) : Entries := fun i j => (tensor Q)⁻¹ i j
def areaWeight (Q : Entries) : ℝ := (8*Real.pi^2 * Real.sqrt (tensor Q).det)⁻¹
def angleRegion := closedBall origin (1/32)

theorem angle_subset : interior ⊆ angleRegion := ball_subset_closedBall

theorem angle_det (h : Q ∈ angleRegion) : 0 < Real.sqrt (tensor Q).det := by
  have hc : matrixCube (tensor Q) (1/32) := by
    change dist Q origin ≤ 1/32 at h
    rw [dist_eq_norm] at h
    have hh (i j : Fin 4) : |Q i j - (1:KineticMatrix) i j| ≤ 1/32 := by
      rw [← Real.norm_eq_abs]
      exact ((norm_le_pi_norm ((Q-origin) i) j).trans (norm_le_pi_norm (Q-origin) i)).trans h
    intro i j
    have he : (1:KineticMatrix) j i = (1:KineticMatrix) i j := by
      simp [Matrix.one_apply,eq_comm]
    have hi := hh j i
    rw [he] at hi
    simp only [tensor,Matrix.of_apply,abs_le]
    constructor <;> linarith only [abs_le.mp (hh i j),abs_le.mp hi]
  have he := det_control (by norm_num) le_rfl hc
  linarith only [abs_le.mp he]

private theorem tensor_entry (Q : Entries) (i j : Fin 4) :
    ContDiffAt ℝ ∞ (fun Q => tensor Q i j) Q :=
  (((entry i j).contDiff.contDiffAt.add (entry j i).contDiff.contDiffAt).div_const 2)

private theorem tensor_det (Q : Entries) : ContDiffAt ℝ ∞ (fun Q => (tensor Q).det) Q := by
  simp_rw [Matrix.det_apply',Fin.prod_univ_four]
  apply ContDiffAt.sum
  intro i _
  exact contDiffAt_const.mul ((((tensor_entry Q _ _).mul
    (tensor_entry Q _ _)).mul (tensor_entry Q _ _)).mul (tensor_entry Q _ _))

theorem areaWeight_smooth (h : Q ∈ angleRegion) :
    ContDiffAt ℝ ∞ areaWeight Q := by
  have hp := angle_det h
  have hh : ContDiffAt ℝ ∞ (fun Q => Real.sqrt (tensor Q).det) Q :=
    (tensor_det Q).sqrt (Real.sqrt_pos.mp hp).ne'
  exact (contDiffAt_const.mul hh).inv (by positivity : 8*Real.pi^2 * Real.sqrt (tensor Q).det ≠ 0)

theorem dualTable_smooth (h : Q ∈ angleRegion) :
    ContDiffAt ℝ ∞ dualTable Q := by
  refine contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => ?_
  simp only [dualTable,Matrix.inv_def,Matrix.smul_apply,smul_eq_mul,Ring.inverse_eq_inv']
  apply ((tensor_det Q).inv (Real.sqrt_pos.mp (angle_det h)).ne').mul
  simp_rw [Matrix.adjugate_fin_succ_eq_det_submatrix,Matrix.det_apply',Fin.prod_univ_three]
  apply ContDiffAt.mul contDiffAt_const
  apply ContDiffAt.sum
  intro k _
  exact contDiffAt_const.mul (((tensor_entry Q _ _).mul
    (tensor_entry Q _ _)).mul (tensor_entry Q _ _))

theorem angle_uniform {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Entries → E} (h : ∀ {Q}, Q ∈ angleRegion → ContDiffAt ℝ ∞ F Q) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ Q ∈ interior, ‖F Q‖ ≤ B ∧ ‖fderiv ℝ F Q‖ ≤ B := by
  have hc : ContinuousOn F angleRegion := fun Q hQ => (h hQ).continuousAt.continuousWithinAt
  have hd : ContinuousOn (fderiv ℝ F) angleRegion :=
    fun Q hQ => ((h hQ).fderiv_right (m:=0) (by simp)).continuousAt.continuousWithinAt
  have hk : IsCompact angleRegion := isCompact_closedBall _ _
  obtain ⟨A,hA⟩ := hk.exists_bound_of_continuousOn hc
  obtain ⟨D,hD⟩ := hk.exists_bound_of_continuousOn hd
  refine ⟨max 0 (max A D),le_max_left _ _,fun Q hQ => ?_⟩
  exact ⟨(hA Q (angle_subset hQ)).trans ((le_max_left _ _).trans (le_max_right _ _)),
    (hD Q (angle_subset hQ)).trans ((le_max_right _ _).trans (le_max_right _ _))⟩

end Critical.TwoLoop.Return.FinitePart
end