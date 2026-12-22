import Critical.ClockFrozenJacobi
import Critical.FastResponse

/-! Appendix C.2. Jacobi's identity in the actual ten coordinates. -/
noncomputable section
namespace Critical.LinearFlow.Meter
open PAM4D FixedMass Coordinates Trajectory.Body Trajectory.Body.Link
open Modes hiding Kinetic
set_option maxHeartbeats 550000

def directionMatrix (J : Kinetic) : KineticMatrix := Matrix.of fun i j => J (index i j)

theorem root_along {a : Kinetic} (ha : ‖a‖ ≤ 1/8) (hp : 0 < root a) (J : Kinetic) :
    HasDerivAt (fun t : ℝ => root (a + t • J))
      (root a * (((G (0,0,a))⁻¹*directionMatrix J).trace/2)) 0 := by
  let Q : ℝ → KineticMatrix := fun t => G (0,0,a + t • J)
  have h₀ : Q 0 = G (0,0,a) := by simp [Q]
  have hg : matrixCube (Q 0) (1/8) := by rw [h₀]; exact cube _ ha
  have hd (i j : Fin 4) : HasDerivAt (fun t => Q t i j) (directionMatrix J i j) 0 := by
    simp only [Q,G,Matrix.of_apply,directionMatrix,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    simpa only [one_mul] using (((hasDerivAt_id' (0:ℝ)).mul_const (J (index i j))).const_add
      (a (index i j))).const_add ((1:KineticMatrix) i j)
  have hq : 0 < Real.sqrt (Q 0).det := by rw [h₀]; exact hp
  have ht := TwoLoop.Physical.Frozen.determinant_deriv hq hg hd
  rw [h₀] at ht
  exact ht

theorem leadingMark_trace {a : Kinetic} (ha : ‖a‖ ≤ 1/8) (hr : ‖a‖ ≤ radius) (J : Kinetic) :
    leadingMark a J = -leading a * ((G (0,0,a))⁻¹*directionMatrix J).trace/2 := by
  have hp := radius_exists.choose_spec.2 a hr
  have ht : HasDerivAt (fun t : ℝ => a + t • J) J 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const J).const_add a
  have hs : DifferentiableAt ℝ leading (a + (0:ℝ) • J) := by
    simpa only [zero_smul,add_zero] using leading_smooth hr
  have hd : HasDerivAt (fun t : ℝ => leading (a + t • J)) (leadingMark a J) 0 := by
    simpa only [Function.comp_def,zero_smul,add_zero,leadingMark] using
      hs.hasFDerivAt.comp_hasDerivAt 0 ht
  have hu := ((root_along ha hp J).const_mul (2*Real.pi^2)).inv
    (by rw [zero_smul,add_zero]; positivity)
  rw [hd.unique hu,zero_smul,add_zero,leading]
  field_simp
  ring

theorem physical_variance_deriv {a : Kinetic} (ha : ‖a‖ ≤ 1/8) (hp : 0 < root a)
    {y : ℝ → ℝ} {dy : ℝ} (hy : 0 < y 0) (hdy : HasDerivAt y dy 0) (J : Kinetic) :
    HasDerivAt (fun t : ℝ => 2*Real.pi^2*root (a + t • J)/y t)
      ((2*Real.pi^2*root a/y 0)*(((G (0,0,a))⁻¹*directionMatrix J).trace/2-dy/y 0)) 0 := by
  apply (((root_along ha hp J).const_mul (2*Real.pi^2)).div hdy hy.ne').congr_deriv
  rw [zero_smul,add_zero]
  field_simp
  ring

end Critical.LinearFlow.Meter
