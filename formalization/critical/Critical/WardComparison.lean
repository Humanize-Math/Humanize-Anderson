import Critical.WardGram

/-! Stability of the constant-mode variance under a centered
square-integrable error, without a prior bound on the new variance. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Wick
open MeasureTheory
open scoped ComplexConjugate
set_option maxHeartbeats 150000
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {A B C D : Ω → ℂ} {a b c d e g q r : ℝ}
variable {η : ℝ}

theorem point_variance (hη : 0 ≤ η) (hu : η ≤ 1) (x y : ℂ) :
    η * |‖x‖^2-‖y‖^2| ≤ η^2*‖y‖^2+2*‖x-y‖^2 := by
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  have hh : ‖x‖+‖y‖ ≤ 2*‖y‖+‖x-y‖ := by linarith only [norm_sub_norm_le x y]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul hh (abs_norm_sub_norm_le x y)
    (abs_nonneg _) (by positivity)) hη).trans ?_
  linarith only [sq_nonneg (η*‖y‖-‖x-y‖),mul_le_mul_of_nonneg_right hu (sq_nonneg ‖x-y‖)]

theorem variance_bound (hη : 0 < η) (hu : η ≤ 1)
    (ha : Integrable (fun x => ‖A x‖^2) μ) (hb : Integrable (fun x => ‖B x‖^2) μ)
    (hd : Integrable (fun x => ‖A x-B x‖^2) μ)
    (hc : (∫ x, ‖B x‖^2 ∂μ) ≤ 2*q)
    (he : (∫ x, ‖A x-B x‖^2 ∂μ) ≤ q*η^2) :
    |(∫ x, ‖A x‖^2 ∂μ)-(∫ x, ‖B x‖^2 ∂μ)| ≤ 4*q*η := by
  have hh := integral_mono (((ha.sub hb).abs).const_mul η)
    ((hb.const_mul (η^2)).add (hd.const_mul 2)) (fun x => point_variance hη.le hu (A x) (B x))
  simp only [Pi.add_apply,Pi.sub_apply] at hh
  rw [integral_const_mul,integral_add (hb.const_mul _) (hd.const_mul _),
    integral_const_mul,integral_const_mul] at hh
  apply le_of_mul_le_mul_left _ hη
  rw [← integral_sub ha hb]
  refine (mul_le_mul_of_nonneg_left abs_integral_le_integral_abs hη.le).trans ?_
  linarith only [hh,he,mul_le_mul_of_nonneg_left hc (sq_nonneg η)]

end Critical.Trajectory.FirstContact.Outer.Wick
