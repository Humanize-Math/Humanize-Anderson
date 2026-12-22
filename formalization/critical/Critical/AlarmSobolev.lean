import FixedMass.RareRayleighWeakPassage
import FixedMass.Parameters

/-! The limiting form inequality after dropping nonnegative later
corrections. The Sobolev estimate is needed only on the limiting
solutions, and gives both of the comparison bounds for the square. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass Filter
open scoped InnerProductSpace Topology

abbrev RealOp := EuclideanRealL2 →L[ℝ] EuclideanRealL2

/-- K is the limiting Dirichlet energy; q represents the squared
modulus of the solution (or any L² test giving the same pairing). -/
structure Energy (h u f : EuclideanRealL2) (C : RealOp) where
  K : ℝ
  q : EuclideanRealL2
  sobolev : Real.sqrt sobolevSq * ‖q‖ ≤ K
  weak : K + ⟪u,C u⟫_ℝ - ⟪h,q⟫_ℝ ≤ ⟪u,f⟫_ℝ

variable {h u f : EuclideanRealL2} {C : RealOp}

theorem Energy.estimate (v : Energy h u f C) (hs : ‖h‖ ≤ (99/100)*Real.sqrt sobolevSq) :
    (1/100)*v.K + ⟪u,C u⟫_ℝ ≤ ⟪u,f⟫_ℝ := by
  have hp := (real_inner_le_norm h v.q).trans (mul_le_mul_of_nonneg_right hs (norm_nonneg _))
  linarith only [v.weak,v.sobolev,hp]

theorem Energy.nonneg (v : Energy h u f C) : 0 ≤ v.K :=
  (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)).trans v.sobolev

theorem Energy.probe (v : Energy h u f C) (hs : ‖h‖ ≤ (99/100)*Real.sqrt sobolevSq)
    (hc : 0 ≤ ⟪u,C u⟫_ℝ) (hl : ‖u‖^2 ≤ v.K + ⟪u,C u⟫_ℝ) :
    ⟪f,u⟫_ℝ ≤ 100*‖f‖^2 := by
  have he : (1/100)*‖u‖^2 ≤ ⟪u,f⟫_ℝ := by linarith only [hc,hl,v.estimate hs]
  have hi := real_inner_le_norm f u
  rw [real_inner_comm] at he
  nlinarith only [he,hi,sq_nonneg (‖u‖-100*‖f‖)]

structure Comparison (h : EuclideanRealL2) where
  C : ℕ → RealOp
  D : RealOp
  R : ℕ → RealOp
  corr_symm : ∀ j x y, ⟪C j x,y⟫_ℝ = ⟪x,C j y⟫_ℝ
  final_symm : ∀ x y, ⟪D x,y⟫_ℝ = ⟪x,D y⟫_ℝ
  corr_pos : ∀ j x, 0 ≤ ⟪x,C j x⟫_ℝ
  final_pos : ∀ x, 0 ≤ ⟪x,D x⟫_ℝ
  increase : ∀ x, 0 ≤ ⟪x,(C 0-D) x⟫_ℝ
  energy : ∀ j f, Energy h (R j f) f (C j)
  free : ∀ f, ‖R 0 f‖^2 ≤ (energy 0 f).K + ⟪R 0 f,D (R 0 f)⟫_ℝ

namespace Comparison
variable (v : Comparison h) (hs : ‖h‖ ≤ (99/100)*Real.sqrt sobolevSq)
include hs

theorem form (f : EuclideanRealL2) :
    ⟪v.R 0 f,(v.C 0-v.D+(1/100:ℝ) • (1 : RealOp)) (v.R 0 f)⟫_ℝ ≤ ⟪v.R 0 f,f⟫_ℝ := by
  rw [ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply,inner_add_right,
    inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
  linarith only [(v.energy 0 f).estimate hs,v.free f,v.final_pos (v.R 0 f)]

theorem form_corr (j : ℕ) (f : EuclideanRealL2) :
    ⟪v.R j f,v.C j (v.R j f)⟫_ℝ ≤ ⟪v.R j f,f⟫_ℝ := by
  linarith only [(v.energy j f).estimate hs,(v.energy j f).nonneg]

end Comparison
end Critical.Shield.Alarm

