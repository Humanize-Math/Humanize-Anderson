import Critical.ContactArcJump
import Critical.ContactArcDiagonal

/-! Initial mode estimate for a general reference matrix. The
quadratic correction uses only the gap and the action of the
multiplication potential on the constant function. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Contact
open PAM4D FixedMass MeasureTheory Modes Readout Shield.Alarm.Mass
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 470000

variable {Z : Type} [MeasurableSpace Z] {δ : ℝ} (y : Contact Z δ)
    (Q : ProbabilityMeasure Z)

def freeEntry (z : Z) :=
  (⟪unitVector, -(y.b.V z unitVector)⟫_ℂ).re

theorem single_error (z : Z) :
    |(arcEntry y.a y.b (-y.s) z).re - y.freeEntry z| ≤
      y.S/δ * ‖y.b.V z unitVector‖^2 := by
  simp only [arcEntry,y.arc_field,field,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.neg_apply,ContinuousLinearMap.mul_apply,inner_add_right,
    Complex.add_re]
  change |(y.freeEntry z + (⟪unitVector, y.b.V z (y.G z (y.b.V z unitVector))⟫_ℂ).re)
    - y.freeEntry z| ≤ _
  rw [add_sub_cancel_left,← y.b.symm]
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  have hu := ((y.G z).le_opNorm (y.b.V z unitVector)).trans
    (mul_le_mul_of_nonneg_right (y.solve z).choose_spec.2 (norm_nonneg _))
  exact (mul_le_mul_of_nonneg_left hu (norm_nonneg _)).trans_eq (by ring)

theorem first_error {C : ℝ} (hC : ∀ z, ‖y.b.V z‖ ≤ C)
    (hi : Integrable (arcEntry y.a y.b (-y.s)) (Q : Measure Z)) :
    |arcMean y.a y.b Q (-y.s) - y.S * ∫ z, y.freeEntry z ∂(Q : Measure Z)| ≤
      y.S*(y.S/δ) * ∫ z, ‖y.b.V z unitVector‖^2 ∂(Q : Measure Z) := by
  have hb (z) := ((y.b.V z).le_opNorm unitVector).trans
    (mul_le_mul_of_nonneg_right (hC z) (norm_nonneg _))
  have hs : Integrable (fun z => ‖y.b.V z unitVector‖^2) (Q : Measure Z) := by
    refine (integrable_const ((C*‖unitVector‖)^2)).mono'
      ((y.b.meas _).norm.pow_const 2).aestronglyMeasurable ?_
    exact .of_forall fun z => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hb z) _
  have hf : Integrable y.freeEntry (Q : Measure Z) := by
    have hm := Complex.continuous_re.measurable.comp
      ((innerSL ℂ unitVector).measurable.comp (y.b.meas unitVector).neg)
    refine (integrable_const (‖unitVector‖*(C*‖unitVector‖))).mono' hm.aestronglyMeasurable ?_
    refine .of_forall fun z => ?_
    rw [Real.norm_eq_abs]
    refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    rw [norm_neg]
    exact mul_le_mul_of_nonneg_left (hb z) (norm_nonneg _)
  have he : (∫ z, arcEntry y.a y.b (-y.s) z ∂(Q : Measure Z)).re =
      ∫ z, (arcEntry y.a y.b (-y.s) z).re ∂(Q : Measure Z) := (integral_re hi).symm
  have hi' : Integrable (fun z => (arcEntry y.a y.b (-y.s) z).re) (Q : Measure Z) := hi.re
  rw [arcMean,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,he,
    show radiusTime (-y.s) = y.S from rfl,← mul_sub,← integral_sub hi' hf,
    abs_mul,abs_of_pos y.positive,mul_assoc,← integral_const_mul]
  exact mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs.trans
    (integral_mono (hi'.sub hf).abs (hs.const_mul _) y.single_error)) y.positive.le

end Critical.Trajectory.FirstContact.Contact
