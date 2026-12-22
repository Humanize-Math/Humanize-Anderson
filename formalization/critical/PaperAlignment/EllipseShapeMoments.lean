import PaperAlignment.EllipseShapeMetric
import PaperAlignment.EllipseShapeAngle

/-! The sum of the first two diagonal response entries in the deformed
profile is the expectation of the deformed squared projection. -/

noncomputable section
namespace Critical.Shape.Ellipse
open PAM4D FixedMass MeasureTheory Set TwoLoop.Return
open scoped Matrix
local notation "X" => Coordinates 4
set_option maxHeartbeats 650000
open TwoLoop.Return.FinitePart Modes
variable (m n : UnitTorusMollifier) {t : ℝ} (i j : Fin 4)

def planeMoment (m : UnitTorusMollifier) :=
  moment origin (pair m).φ 0 0 + moment origin (pair m).φ 1 1

theorem plane_fraction :
    planeMoment m = ∫ x, (pair m).φ x * fraction x := by
  have h (i : Fin 4) := ratio_int (density_int (pair m)) origin_mem i i
  change (∫ x, ratioEntry origin 0 0 x * (pair m).φ x) +
    (∫ x, ratioEntry origin 1 1 x * (pair m).φ x) = _
  rw [← integral_add (h 0) (h 1)]
  apply integral_congr_ae
  filter_upwards with x
  simp only [ratioEntry,origin_id,inv_one,matrixForm_one,fraction]
  change x 0 * x 0 / square x * (pair m).φ x + x 1 * x 1 / square x * (pair m).φ x = _
  ring

theorem plane_deformed {a : ℝ} (ha : 0 < a) :
    planeMoment (deform m ha) =
      ∫ x, (pair m).φ x * (a^2*fraction x/lengthFactor a (fraction x)) := by
  have hm : Measurable (fun x => (pair (deform m ha)).φ x * fraction x) := by
    refine (pair (deform m ha)).smooth.continuous.measurable.mul ?_
    unfold fraction square
    fun_prop
  rw [plane_fraction,← transport _ (stretch_volume ha) _ hm]
  simp only [pair_stretch,fraction_stretch]

theorem angle_deformed {a : ℝ} (ha : 0 < a) :
    angleSum m (deform m ha) 0 1 = (1/(8*Real.pi^2))*
      ((∫ x, (pair m).φ x * (a^2*fraction x/lengthFactor a (fraction x))) -
       ∫ x, (pair m).φ x * fraction x) := by
  rw [angle_sum_diff,← plane_deformed m ha,← plane_fraction m]
  rfl

end Critical.Shape.Ellipse
end
