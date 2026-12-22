import PaperAlignment.WaveCancelAngleInv

/-! The inverse quadratic-form quotient is homogeneous of degree zero.
Its first derivative with respect to the matrix has the same uniform
bound at all spatial radii, including the totalized value at zero. -/
noncomputable section
namespace Critical.TwoLoop.Return.FinitePart
open Filter MeasureTheory Set Metric PAM4D FixedMass Modes
open scoped Topology ContDiff ComplexConjugate Matrix
set_option maxHeartbeats 850000
local notation "X" => Coordinates 4
variable (m n : UnitTorusMollifier) {t : ℝ} {Q : Entries} {f : X → ℝ} {B : ℝ}

def angleLine (x : X) := -exponent (1,x)

theorem angleLine_apply (x : X) (Q : Entries) :
    angleLine x (dualTable Q) = matrixForm (tensor Q)⁻¹ x := by
  rw [angleLine,ContinuousLinearMap.neg_apply,exponent_apply]
  simp only [neg_one_mul,neg_neg]
  rfl

theorem angleLine_bound (x : X) : ‖angleLine x‖ ≤ 4*squareSum x := by
  rw [angleLine,norm_neg]
  have h := exponent_norm (1,x) zero_le_one
  simpa only [rad,one_mul] using h

def angleGrad (Q : Entries) (i j : Fin 4) (x : X) : Entries →L[ℝ] ℝ :=
  (x i*x j) • (-((matrixForm (tensor Q)⁻¹ x)^2)⁻¹ •
    ((angleLine x).comp (fderiv ℝ dualTable Q)))

theorem angle_gradient (hQ : Q ∈ interior) (i j : Fin 4) (x : X) :
    HasFDerivAt (fun Q => ratioEntry Q i j x) (angleGrad Q i j x) Q := by
  by_cases hx : x = 0
  · subst x
    simp only [ratioEntry,angleGrad,Pi.zero_apply,mul_zero,zero_div,zero_smul]
    exact hasFDerivAt_const _ _
  have h₀ := (dualTable_smooth (angle_subset hQ)).differentiableAt (by simp)
  have he : HasFDerivAt (fun R => matrixForm (tensor R)⁻¹ x)
      ((angleLine x).comp (fderiv ℝ dualTable Q)) Q := by
    have hh := (angleLine x).hasFDerivAt.comp Q h₀.hasFDerivAt
    simpa only [Function.comp_def,angleLine_apply] using hh
  have hp := Real.sqrt_pos.mp (dual_pos hQ hx)
  have hd := ((hasDerivAt_inv hp.ne').comp_hasFDerivAt Q he).const_mul (x i*x j)
  simpa only [Function.comp_def,ratioEntry,angleGrad,div_eq_mul_inv] using hd

theorem angle_gradient_bound (hQ : Q ∈ interior) (i j : Fin 4) (x : X) :
    ‖angleGrad Q i j x‖ ≤ 16*‖fderiv ℝ dualTable Q‖ := by
  by_cases hx : x = 0
  · subst x
    simp only [angleGrad,Pi.zero_apply,mul_zero,zero_smul,norm_zero]
    positivity
  let d := matrixForm (tensor Q)⁻¹ x
  have hd : 0 < d := Real.sqrt_pos.mp (dual_pos hQ hx)
  have he : |x i*x j| ≤ 2*d := by
    have h := ratio_le hQ i j x
    rwa [ratioEntry,abs_div,abs_of_pos hd,div_le_iff₀ hd] at h
  have hf : 4*squareSum x ≤ 8*d := by
    linarith only [show squareSum x/2 ≤ d from dual_elliptic hQ x]
  let F := (angleLine x).comp (fderiv ℝ dualTable Q)
  refine (norm_smul_le (x i*x j) (-((d^2)⁻¹) • F)).trans
    ((mul_le_mul_of_nonneg_left (norm_smul_le (-((d^2)⁻¹)) F) (norm_nonneg _)).trans ?_)
  rw [norm_neg,Real.norm_eq_abs,Real.norm_of_nonneg (by positivity : 0 ≤ (d^2)⁻¹)]
  unfold F
  refine (mul_le_mul he (mul_le_mul_of_nonneg_left
    (((angleLine x).opNorm_comp_le _).trans
      (mul_le_mul_of_nonneg_right ((angleLine_bound x).trans hf) (norm_nonneg _)))
    (by positivity : 0 ≤ (d^2)⁻¹)) (by positivity) (by positivity)).trans_eq ?_
  field_simp
  ring

end Critical.TwoLoop.Return.FinitePart
end