import PaperAlignment.EllipseShapeReal
import PaperAlignment.EllipseShapeMoments
import PaperAlignment.EllipsePolar

/-! Exact scalar and kinetic responses to a volume-preserving two-plane
dilation of any admissible radial profile. -/

noncomputable section
namespace Critical.Shape.Ellipse
open PAM4D FixedMass MeasureTheory Set TwoLoop.Return
open scoped Matrix
local notation "X" => Coordinates 4
set_option maxHeartbeats 650000

variable (m : UnitTorusMollifier) (hm : radial m) {a : ℝ}

include hm in
theorem correction_diff (ha : 0 < a) :
    correction (deform m ha) - correction m =
      (1/2) * ∫ t in (0:ℝ)..1, Real.log (a^2*t + (a⁻¹)^2*(1-t)) := by
  rw [finite_difference]
  exact congrArg ((1/2:ℝ) * ·) (radial_average (blend m).smooth.continuous
    (density_int (blend m)) (blend m).mass (blend_radial m hm) (log_factor_cont ha))

include hm in
theorem angle_diff (ha : 0 < a) :
    angleSum m (deform m ha) 0 1 = (1/(8*Real.pi^2))*
      ((∫ t in (0:ℝ)..1, a^2*t/(a^2*t+(a⁻¹)^2*(1-t))) - 1/2) := by
  have hh {F : ℝ → ℝ} (hF : ContinuousOn F (Icc (0:ℝ) 1)) :=
    radial_average (pair m).smooth.continuous (density_int (pair m)) (pair m).mass
      (pair_radial m hm) hF
  have he : (∫ x, (pair m).φ x * fraction x) = 1/2 := by
    refine (hh (F := fun t => t) continuousOn_id).trans ?_
    rw [integral_id]
    norm_num
  rw [angle_deformed,hh (ratio_factor_cont ha),he]
  rfl

end Critical.Shape.Ellipse
end
