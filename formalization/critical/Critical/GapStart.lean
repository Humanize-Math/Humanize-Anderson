import Critical.GapComparison
import Critical.FreeReference

/-!
# Initial screened gap and the microscopic kinetic estimate

The reference energy can exceed the isotropic energy by a factor 3/2.
At time t its screening term therefore dominates the isotropic one at
time 3t/2. With the principal coefficient at least 3/4 the unperturbed
lower bound is 1/(2t). The bounded initial potential costs at most 1/(8t).
-/
noncomputable section
namespace Critical.Screen
open PAM4D FixedMass
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 600000

variable {A : Readout.Hamiltonian} {a : RealAxis.HeatSymbol} {t : ℝ}

private theorem form_estimate (V : UnitTorusOperator) (u : UnitTorusL2) :
    |(⟪V u,u⟫_ℂ).re| ≤ ‖V‖*‖u‖^2 := by
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm (V u) u).trans ?_)
  rw [sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (V.le_opNorm _) (norm_nonneg _)

private theorem free_lower (ht : 0 < t) (u : UnitTorusDomain) :
    t⁻¹*‖(u : UnitTorusL2)‖^2 ≤
      (⟪bareDomainOperator 1 u,(u : UnitTorusL2)⟫_ℂ).re +
      (⟪freeCorrection 1 t zero_lt_one ht u,(u : UnitTorusL2)⟫_ℂ).re := by
  have hh := regularizedFree_re_inner_ge zero_lt_one ht u
  rw [← inner_conj_symm,Complex.conj_re,regularizedFree,LinearMap.add_apply,
    LinearMap.comp_apply,Submodule.subtype_apply,ContinuousLinearMap.coe_coe,
    inner_add_left,Complex.add_re] at hh
  exact hh

theorem bare_nonneg (u : UnitTorusDomain) :
    0 ≤ (⟪bareDomainOperator 1 u,(u : UnitTorusL2)⟫_ℂ).re := by
  have hh := free_lower zero_lt_one u
  have hu := (abs_le.mp (form_estimate (freeCorrection 1 1 zero_lt_one zero_lt_one) u)).2
  have hv := hu.trans (mul_le_mul_of_nonneg_right (freeCorrection_norm_le _ _) (sq_nonneg _))
  linarith only [hh,hv]

theorem kinetic_coeff (p : Readout.Principal A) {r : ℝ} (hc : r ≤ p.c) (u : UnitTorusDomain) :
    r*(⟪bareDomainOperator 1 u,(u : UnitTorusL2)⟫_ℂ).re -
      ‖p.V‖*‖(u : UnitTorusL2)‖^2 ≤ (⟪A u,(u : UnitTorusL2)⟫_ℂ).re := by
  rw [p.lowerOrder,inner_add_left,Complex.add_re,inner_smul_left,Complex.conj_ofReal,
    Complex.re_ofReal_mul,sub_eq_add_neg]
  exact add_le_add (mul_le_mul_of_nonneg_right hc (bare_nonneg u))
    (abs_le.mp (form_estimate p.V u)).1

theorem kinetic_start (p : Readout.Principal A) (hc : 3/4 ≤ p.c) (u : UnitTorusDomain) :
    1/2*(⟪bareDomainOperator 1 u,(u : UnitTorusL2)⟫_ℂ).re -
      ‖p.V‖*‖(u : UnitTorusL2)‖^2 ≤ (⟪A u,(u : UnitTorusL2)⟫_ℂ).re :=
  kinetic_coeff p (by linarith only [hc]) u

theorem initial_free (ht : 0 < t) (ha : ∀ k, a.ω k ≤ 3/2*massiveFrequency 1 k)
    (u : UnitTorusDomain) :
    (1/2)/t*‖(u : UnitTorusL2)‖^2 ≤
      3/4*(⟪bareDomainOperator 1 u,(u : UnitTorusL2)⟫_ℂ).re +
      (⟪corr a t u,(u : UnitTorusL2)⟫_ℂ).re := by
  have hs : 0 < 3*t/2 := by positivity
  have he : (⟪corr iso (3*t/2) u,(u : UnitTorusL2)⟫_ℂ).re ≤
      (⟪corr a t u,(u : UnitTorusL2)⟫_ℂ).re := by
    refine hasSum_le (fun k => ?_) (corr_sum iso hs u) (corr_sum a ht u)
    have hω : 2/3*a.ω k ≤ massiveFrequency 1 k := by linarith only [ha k]
    have hk := corr_rescale hs (a.pos k) (by norm_num : (0:ℝ) < 2/3) (by norm_num) hω
    rw [show 3*t/2*(2/3) = t by ring] at hk
    exact mul_le_mul_of_nonneg_right hk (sq_nonneg _)
  rw [corr_iso hs] at he
  rw [show (1/2)/t = (3/4)*(3*t/2)⁻¹ by field_simp; ring]
  linarith only [he,free_lower hs u,corr_pos a ht u]

theorem start (p : Readout.Principal A) {a : RealAxis.HeatSymbol} {t : ℝ}
    (ht : 0 < t) (hV : t*‖p.V‖ ≤ 1/8) (hc : 3/4 ≤ p.c)
    (ha : ∀ k, a.ω k ≤ 3/2*massiveFrequency 1 k) (u : UnitTorusDomain) :
    (3/8)/t*‖(u : UnitTorusL2)‖^2 ≤ (⟪A u,(u : UnitTorusL2)⟫_ℂ).re +
      (⟪corr a t u,(u : UnitTorusL2)⟫_ℂ).re := by
  have hv : ‖p.V‖ ≤ (1/8)/t := (le_div_iff₀ ht).mpr (by rwa [mul_comm])
  rw [show (3/8)/t = (1/2)/t - (1/8)/t by ring]
  linarith only [initial_free ht ha u,kinetic_coeff p hc u,
    mul_le_mul_of_nonneg_right hv (sq_nonneg ‖(u : UnitTorusL2)‖)]

end Critical.Screen

