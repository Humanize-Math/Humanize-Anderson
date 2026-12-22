import PaperAlignment.TalentiProfile
import PaperAlignment.FormDomain

/-! The physical Euclidean L² isometry induced by x = Bᵀ y. -/
noncomputable section
namespace Critical.Modes.Anisotropic
open PAM4D FixedMass MeasureTheory Matrix Filter
open Form (H V Op grad value)
open scoped Matrix ENNReal InnerProductSpace
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 145000
set_option maxRecDepth 3100

variable {B : KineticMatrix} (h : B.det ≠ 0)
local notation "μ" => (volume : Measure X)


theorem quasi : Measure.QuasiMeasurePreserving (change h) μ μ := by
  refine ⟨(change h).continuous.measurable,?_⟩
  rw [change_law]
  intro s hs
  rw [Measure.smul_apply,hs,smul_zero]

include h in
theorem inv_det : (B⁻¹).det ≠ 0 := by
  rw [Matrix.det_nonsing_inv,Ring.inverse_eq_inv]
  exact inv_ne_zero h

theorem undo (x : X) : change h (change (inv_det h) x) = x := by
  change Bᵀ *ᵥ ((B⁻¹)ᵀ *ᵥ x) = _
  rw [Matrix.mulVec_mulVec,← Matrix.transpose_mul,Matrix.nonsing_inv_mul _
    (isUnit_iff_ne_zero.mpr h),Matrix.transpose_one,Matrix.one_mulVec]

theorem undo' (x : X) : change (inv_det h) (change h x) = x := by
  apply (change h).injective
  exact undo h _

def jac (B : KineticMatrix) := Real.sqrt |B.det|

include h in
theorem jac_pos : 0 < jac B := Real.sqrt_pos.mpr (abs_pos.mpr h)

theorem jac_sq (B : KineticMatrix) : jac B ^ 2 = |B.det| := Real.sq_sqrt (abs_nonneg _)

theorem jac_inv (B : KineticMatrix) : jac (B⁻¹) = (jac B)⁻¹ := by
  rw [jac,jac,Matrix.det_nonsing_inv,Ring.inverse_eq_inv,abs_inv,Real.sqrt_inv]

def pullFun (f : X → ℝ) (x : X) := jac B * f (change h x)

theorem pull_mem {f : X → ℝ} (hf : MemLp f 2 μ) : MemLp (pullFun h f) 2 μ :=
  (change_mem h hf).const_mul _

def pullL (f : H) : H := (pull_mem h (Lp.memLp f)).toLp _

theorem pullL_coe (f : H) : ⇑(pullL h f) =ᵐ[μ] pullFun h f :=
  (pull_mem h (Lp.memLp f)).coeFn_toLp

theorem pullL_norm (f : H) : ‖pullL h f‖ = ‖f‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← Form.square,← Form.square]
  have he : (∫ x, (pullL h f x)^2) = ∫ x, |B.det| * (f (change h x))^2 := by
    apply integral_congr_ae
    filter_upwards [pullL_coe h f] with x hx
    rw [hx,pullFun,mul_pow,jac_sq]
  rw [he,integral_const_mul,change_integral h (fun x => (f x)^2),
    mul_inv_cancel_left₀ (abs_pos.mpr h).ne']

end Critical.Modes.Anisotropic
