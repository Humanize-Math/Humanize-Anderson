import PaperAlignment.RealFiniteFubini
import PaperAlignment.FiniteClock

/-! The finite correction in physical coordinates. For a symmetric matrix,
the logarithm is evaluated at the square root of the inverse quadratic form. -/
noncomputable section
namespace Critical.TwoLoop.Return.FinitePart
open Filter MeasureTheory Set PAM4D FixedMass Modes
open scoped Topology Matrix
set_option maxHeartbeats 550000
local notation "X" => Coordinates 4
variable (m : UnitTorusMollifier) {t : ℝ} {Q : Entries}

theorem balance_integral (hQ : Q ∈ interior) :
    (∫ x, heatBalance m Q x) =
    (2 * Real.log 2 - eulerConstant) - ∫ x, physicalLog m Q x := by
  calc
    _ = ∫ x, (blend m).φ x * (2 * Real.log 2 - eulerConstant) - physicalLog m Q x := by
      apply integral_congr_ae
      filter_upwards [ne_zero_ae] with x hx
      exact balance_value m hQ hx
    _ = _ := by
      rw [integral_sub ((density_int (blend m)).mul_const _) (physicalLog_integrable m hQ),
        integral_mul_const,(blend m).mass,one_mul]

theorem real_finite (hQ : Q ∈ interior) :
    C m Q = 1/8 + (eulerConstant - Real.log 2)/2 + (1/2) * ∫ x, physicalLog m Q x := by
  rw [C,B,d_eq,constantTerm,regular_physical m hQ,balance_integral m hQ]
  have hl := scalar_lead hQ
  have hf := factor_pos
  field_simp
  ring

theorem real_finite_symmetric (hQ : Q ∈ interior) (hs : ∀ i j, Q i j = Q j i) :
    let f := fun x => ((pair m).φ x + (pair (pair m)).φ x) *
      Real.log (Real.sqrt (matrixForm (Matrix.of Q)⁻¹ x))
    Integrable f ∧ C m Q = 1/8 + (eulerConstant - Real.log 2)/2 + (1/2) * ∫ x, f x := by
  have hh := And.intro (physicalLog_integrable m hQ) (real_finite m hQ)
  unfold physicalLog dualRadius at hh
  rwa [tensor_eq hs] at hh

theorem real_finite_identity :
    let f := fun x => ((pair m).φ x + (pair (pair m)).φ x) *
      Real.log (Real.sqrt (squareSum x))
    Integrable f ∧ C m origin = 1/8 + (eulerConstant - Real.log 2)/2 + (1/2) * ∫ x, f x := by
  have he : tensor origin = 1 := tensor_eq (fun i j => by simp [origin,Matrix.one_apply,eq_comm])
  have hh := And.intro (physicalLog_integrable m origin_mem) (real_finite m origin_mem)
  unfold physicalLog dualRadius at hh
  simpa only [he,inv_one,matrixForm_one] using hh


end Critical.TwoLoop.Return.FinitePart
end

noncomputable section
namespace Critical.Trajectory
open MeasureTheory PAM4D FixedMass TwoLoop Modes Lifts
open TwoLoop.Return TwoLoop.Return.FinitePart
variable (m : UnitTorusMollifier)

theorem coefficient_physical {z : MatrixData} (hz : clockMatrix z ∈ interior) :
    let f := fun x => ((pair m).φ x + (pair (pair m)).φ x) *
      Real.log (Real.sqrt (matrixForm (Body.G (0,0,z))⁻¹ x))
    Integrable f ∧ paperCoefficient m z =
      1/8 + (eulerConstant - Real.log 2)/2 + (1/2) * ∫ x, f x :=
  real_finite_symmetric m hz (Body.symm _)

theorem coefficient_identity :
    let f := fun x => ((pair m).φ x + (pair (pair m)).φ x) * Real.log (Real.sqrt (squareSum x))
    Integrable f ∧ paperCoefficient m 0 =
      1/8 + (eulerConstant - Real.log 2)/2 + (1/2) * ∫ x, f x := by
  rw [paperCoefficient, Function.comp_apply, clockMatrix_zero]
  exact real_finite_identity m

end Critical.Trajectory
end
