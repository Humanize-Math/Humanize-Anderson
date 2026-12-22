import PaperAlignment.EllipseShapeMetric
import PaperAlignment.ShapeFamily

/-! Transporting both physical logarithmic convolutions of the true
mollifier. No condition on the size of the dilation other than positivity. -/

noncomputable section
namespace Critical.Shape.Ellipse
open PAM4D FixedMass MeasureTheory Set TwoLoop.Return
open scoped Matrix
local notation "X" => Coordinates 4
set_option maxHeartbeats 650000

variable (m : UnitTorusMollifier) {a : ℝ}

theorem blend_radial (hm : radial m) : radial (blend m) := by
  intro x y he
  have hp := pair_radial m hm
  have hpp := pair_radial (pair m) hp
  simp only [blend,hp x y he,hpp x y he]

private def logWeight (m : UnitTorusMollifier) (x : X) :=
  ((pair m).φ x + (pair (pair m)).φ x) * Real.log (Real.sqrt (square x))

private theorem logWeight_measurable : Measurable (logWeight m) := by
  refine ((pair m).smooth.continuous.measurable.add
    (pair (pair m)).smooth.continuous.measurable).mul ?_
  unfold square
  fun_prop

theorem finite_difference (ha : 0 < a) :
    correction (deform m ha) - correction m =
      (1/2) * ∫ x, (blend m).φ x * Real.log (lengthFactor a (fraction x)) := by
  let n := deform m ha
  have h (f : UnitTorusMollifier) : Integrable (logWeight f) ∧
      correction f = 1/8 + (TwoLoop.Return.FinitePart.eulerConstant-Real.log 2)/2 +
        (1/2) * ∫ x, logWeight f x :=
    Trajectory.coefficient_identity f
  have h₁ : Integrable (fun x => logWeight n (stretch a x)) :=
    ((stretch_volume ha).integrable_comp (h n).1.aestronglyMeasurable).mpr (h n).1
  change correction n - correction m = _
  rw [(h n).2,(h m).2,add_sub_add_left_eq_sub,← mul_sub,
    ← transport _ (stretch_volume ha) _ (logWeight_measurable n),← integral_sub h₁ (h m).1]
  congr 1
  apply integral_congr_ae
  have hne : ∀ᵐ x : X ∂volume, x ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [hne] with x hx
  simp only [logWeight,n,pair_stretch,twice_stretch]
  rw [← mul_sub,log_diff ha hx]
  simp only [blend]
  ring

end Critical.Shape.Ellipse
end
