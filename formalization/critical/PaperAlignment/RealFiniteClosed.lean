import PaperAlignment.RealFiniteEuler

/-! Closed reference cubes within the working neighborhood. Each convolution
can be integrated absolutely before the two values are added. -/
noncomputable section
namespace Critical.TwoLoop.Return.FinitePart
open Filter MeasureTheory Set PAM4D FixedMass Modes
open scoped Topology Matrix
set_option maxHeartbeats 550000
local notation "X" => Coordinates 4
variable (m : UnitTorusMollifier) {t : ℝ} {Q : Entries}

theorem log_term (hQ : Q ∈ interior) (v : UnitTorusMollifier)
    (hv : ∀ x, v.φ x ≤ (pair m).φ x + (pair (pair m)).φ x) :
    Integrable (fun x => v.φ x * Real.log (dualRadius Q x)) := by
  have hm := v.smooth.continuous.measurable
  have hr := (dual_cont Q).measurable.log
  refine (physicalLog_integrable m hQ).mono (hm.mul hr).aestronglyMeasurable ?_
  filter_upwards with x
  have hp := v.nonneg x
  rw [physicalLog,norm_mul,norm_mul,Real.norm_of_nonneg hp,
    Real.norm_of_nonneg (hp.trans (hv x))]
  exact mul_le_mul_of_nonneg_right (hv x) (norm_nonneg _)

theorem log_separate (hQ : Q ∈ interior) :
    Integrable (fun x => (pair m).φ x * Real.log (dualRadius Q x)) ∧
    Integrable (fun x => (pair (pair m)).φ x * Real.log (dualRadius Q x)) :=
  ⟨log_term m hQ _ (fun x => le_add_of_nonneg_right ((pair (pair m)).nonneg x)),
    log_term m hQ _ (fun x => le_add_of_nonneg_left ((pair m).nonneg x))⟩

theorem cube_inside {G : KineticMatrix} {η : ℝ} (hη : η < 1/32) (hG : matrixCube G η) :
    (fun i j => G i j) ∈ interior := by
  change dist (fun i j => G i j) origin < 1/32
  have hp : 0 ≤ η := (abs_nonneg _).trans (hG 0 0)
  refine lt_of_le_of_lt ((dist_pi_le_iff hp).mpr fun i => ?_) hη
  refine (dist_pi_le_iff hp).mpr fun j => ?_
  rw [Real.dist_eq]
  exact hG i j

theorem real_finite_closed {G : KineticMatrix} {η : ℝ}
    (hη : η < 1/32) (hG : matrixCube G η) (hs : ∀ i j, G i j = G j i) :
    let f := fun x => ((pair m).φ x + (pair (pair m)).φ x) *
      Real.log (Real.sqrt (matrixForm G⁻¹ x))
    Integrable f ∧ Integrable (fun x => |f x|) ∧
      C m (fun i j => G i j) = 1/8 + (eulerConstant - Real.log 2)/2 + (1/2) * ∫ x, f x := by
  have hr := real_finite_symmetric m (cube_inside hη hG) hs
  exact ⟨hr.1,hr.1.abs,hr.2⟩

end Critical.TwoLoop.Return.FinitePart
end
