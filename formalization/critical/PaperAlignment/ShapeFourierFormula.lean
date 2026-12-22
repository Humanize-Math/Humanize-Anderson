import PaperAlignment.ShapeFourier

/-! The sign, integrability and Fourier normalization of the correction
in the coupling transport, Part II equation preceding §17.1. -/
noncomputable section
namespace Critical.TwoLoop.Return.FinitePart
open Filter MeasureTheory Set Metric PAM4D FixedMass Modes
open scoped Topology ContDiff ComplexConjugate
set_option maxHeartbeats 1400000
local notation "X" => Coordinates 4
variable (m n : UnitTorusMollifier) {t : ℝ} {Q : Entries}

def spectrumDifference (Q : Entries) (p : X) :=
  ((spectrum m p)^2 + spectrum m p - (spectrum n p)^2 - spectrum n p) /
    (matrixForm (Matrix.of Q) p)^2

theorem difference_raw (hQ : Q ∈ interior) :
    Integrable (spectrumDifference m n Q) ∧
    C m Q - C n Q = -2 / (d Q * (2*Real.pi)^4) * ∫ p, spectrumDifference m n Q p := by
  obtain ⟨hi,he⟩ := regular_difference m n (interior_cube hQ)
  have heq : spectrumDifference m n Q = (fun p => 2 * diff m n Q p) := by
    funext p
    unfold spectrumDifference diff density
    ring
  rw [heq]
  refine ⟨hi.const_mul 2,?_⟩
  rw [integral_const_mul,← he]
  unfold C B constantTerm factor
  rw [div_mul_eq_div_div]
  ring

theorem difference_origin :
    let f := fun p : X =>
      ((spectrum m p)^2 + spectrum m p - (spectrum n p)^2 - spectrum n p) /
        (squareSum p)^2
    Integrable f ∧ Integrable (fun p => |f p|) ∧
    C m origin - C n origin = -2 / (d₀ * (2*Real.pi)^4) * ∫ p, f p := by
  have hh := difference_raw m n origin_mem
  have hi : Matrix.of origin = (1 : KineticMatrix) := by
    ext i j
    simp [origin,Matrix.one_apply]
  have ht : tensor origin = 1 := tensor_eq (fun i j => by simp [origin,Matrix.one_apply,eq_comm])
  unfold spectrumDifference at hh
  simp only [d,hi,matrixForm_one,ht,Matrix.det_one,Real.sqrt_one,div_one] at hh
  exact ⟨hh.1,hh.1.abs,hh.2⟩

end Critical.TwoLoop.Return.FinitePart
