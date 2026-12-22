import PaperAlignment.TalentiL2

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

def pull : H →ₗᵢ[ℝ] H where
  toFun := pullL h
  map_add' f g := by
    apply Lp.ext
    have hg := (quasi h).ae (Lp.coeFn_add f g)
    filter_upwards [pullL_coe h (f+g),pullL_coe h f,pullL_coe h g,Lp.coeFn_add (pullL h f) (pullL h g),hg]
      with x h₁ h₂ h₃ h₄ h₅
    change (f+g : H) (change h x) = f (change h x) + g (change h x) at h₅
    simp only [h₁,h₄,Pi.add_apply,h₂,h₃,pullFun,h₅,mul_add]
  map_smul' c f := by
    apply Lp.ext
    have hf := (quasi h).ae (Lp.coeFn_smul c f)
    filter_upwards [pullL_coe h (c • f),pullL_coe h f,Lp.coeFn_smul c (pullL h f),hf]
      with x h₁ h₂ h₃ h₄
    change (c • f : H) (change h x) = c * f (change h x) at h₄
    change pullL h (c • f) x = (c • pullL h f : H) x
    simp only [h₁,h₃,Pi.smul_apply,h₂,pullFun,h₄,smul_eq_mul]
    ring
  norm_map' := pullL_norm h


theorem pull_coe {f : H} {g : X → ℝ} (he : ⇑f =ᵐ[μ] g) :
    ⇑(pull h f) =ᵐ[μ] pullFun h g := by
  refine (pullL_coe h f).trans ?_
  filter_upwards [(quasi h).ae he] with x hx
  exact congrArg (jac B * ·) hx

theorem pull_left (u : H) : pull (inv_det h) (pull h u) = u := by
  apply Lp.ext
  refine (pull_coe (inv_det h) (pullL_coe h u)).trans (.of_forall fun x => ?_)
  rw [pullFun,pullFun,undo,jac_inv,inv_mul_cancel_left₀ (jac_pos h).ne']

theorem pull_right (u : H) : pull h (pull (inv_det h) u) = u := by
  apply Lp.ext
  refine (pull_coe h (pullL_coe (inv_det h) u)).trans (.of_forall fun x => ?_)
  rw [pullFun,pullFun,undo',jac_inv,mul_inv_cancel_left₀ (jac_pos h).ne']

def unitary : H ≃ₗᵢ[ℝ] H where
  toLinearEquiv := { (pull h).toLinearMap with
    toFun := pull h
    invFun := pull (inv_det h)
    left_inv := pull_left h
    right_inv := pull_right h }
  norm_map' := (pull h).norm_map

def potential (v : H) : H := (jac B)⁻¹ • unitary h v

theorem potential_coe (v : H) : ⇑(potential h v) =ᵐ[μ] fun x => v (change h x) := by
  filter_upwards [Lp.coeFn_smul ((jac B)⁻¹) (unitary h v),pullL_coe h v] with x hx hy
  exact hx.trans (show (jac B)⁻¹ * pullL h v x = v (change h x) by
    rw [hy,pullFun,inv_mul_cancel_left₀ (jac_pos h).ne'])

theorem potential_norm (v : H) : ‖potential h v‖ = (jac B)⁻¹ * ‖v‖ := by
  rw [potential,norm_smul,LinearIsometryEquiv.norm_map,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (jac_pos h))]

end Critical.Modes.Anisotropic
