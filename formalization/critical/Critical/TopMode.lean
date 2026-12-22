import Critical.NodeMeasurable
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.Normed.Operator.Compact

/-!
# Attainment of the top mode of a positive compact operator

Testing positivity on ‖T‖u − Tu controls the residual of an approximate
maximizer. The same residual bound on the image of the closed unit ball
passes by continuity to its compact closure. Hence any point of maximum
norm in that closure is a top eigenvector as soon as T is nonzero.
-/
noncomputable section
namespace Critical.Modes
open PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

variable {T : Operator}

private theorem form_upper (T : Operator) (u : UnitTorusL2) :
    (⟪T u,u⟫_ℂ).re ≤ ‖T‖*‖u‖^2 := by
  refine (Complex.re_le_norm _).trans ((norm_inner_le_norm (T u) u).trans ?_)
  rw [sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (T.le_opNorm _) (norm_nonneg _)

theorem square_bound (hp : T.IsPositive) (u : UnitTorusL2) :
    ‖T u‖^2 ≤ ‖T‖*(⟪T u,u⟫_ℂ).re := by
  by_cases hn : T = 0
  · simp [hn]
  have hs := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hp.isSelfAdjoint
  have he : (⟪T u,T u⟫_ℂ).re = ‖T u‖^2 :=
    (norm_sq_eq_re_inner (𝕜 := ℂ) (T u)).symm
  have h : 0 ≤ (⟪T ((‖T‖:ℂ) • u - T u),(‖T‖:ℂ) • u - T u⟫_ℂ).re :=
    hp.inner_nonneg_left _
  simp only [map_sub,map_smul,inner_sub_left,inner_sub_right,inner_smul_left,inner_smul_right,
    Complex.conj_ofReal,hs.apply_clm (T u) u,Complex.sub_re,Complex.re_ofReal_mul,he] at h
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hn)
  linarith only [h,form_upper T (T u)]

theorem residual_bound (hp : T.IsPositive) (u : UnitTorusL2) :
    ‖T u - (‖T‖:ℂ) • u‖^2 ≤ ‖T‖^2*‖u‖^2 - ‖T u‖^2 := by
  rw [norm_sub_sq (𝕜 := ℂ),inner_smul_right,norm_smul,Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg _),mul_pow]
  change ‖T u‖^2 - 2*((‖T‖:ℂ)*⟪T u,u⟫_ℂ).re + _ ≤ _
  rw [Complex.re_ofReal_mul]
  linarith only [square_bound hp u]

/-- Every image of the closed unit ball satisfies this closed condition. -/
private theorem image_bound (hp : T.IsPositive) (u : UnitTorusL2) (hu : ‖u‖ ≤ 1) :
    ‖T (T u) - (‖T‖:ℂ) • T u‖^2 ≤ ‖T‖^2*(‖T‖^2 - ‖T u‖^2) := by
  rw [← map_smul,← map_sub]
  refine (pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm _) 2).trans ?_
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_left ((residual_bound hp u).trans ?_) (sq_nonneg _)
  exact sub_le_sub (mul_le_of_le_one_right (sq_nonneg _)
    (pow_le_one₀ (norm_nonneg _) hu)) le_rfl

private theorem unit_norm {v : UnitTorusL2} (hv : v ≠ 0) :
    ‖(‖v‖:ℂ)⁻¹ • v‖ = 1 := by
  rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
    inv_mul_cancel₀ (norm_pos_iff.mpr hv).ne']

private theorem ball_bound {m : ℝ} (hm : 0 ≤ m)
    (h : ∀ v : UnitTorusL2, ‖v‖ ≤ 1 → ‖T v‖ ≤ m) : ‖T‖ ≤ m := by
  apply T.opNorm_le_bound hm
  intro u
  by_cases hu : u = 0
  · simp [hu]
  have hg := h _ (unit_norm hu).le
  rw [map_smul,norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
    inv_mul_le_iff₀ (norm_pos_iff.mpr hu),mul_comm ‖u‖] at hg
  exact hg

/-- A compact positive operator has a normalized top mode. -/
theorem top_mode (hp : T.IsPositive) (hc : IsCompactOperator T) (hn : T ≠ 0) :
    ∃ v : UnitTorusL2, ‖v‖ = 1 ∧ T v = (‖T‖:ℂ) • v := by
  let K := closure (T '' Metric.closedBall 0 1)
  have hk : IsCompact K :=
    IsCompactOperator.isCompact_closure_image_closedBall (f := T.toLinearMap) hc 1
  have nonempty : K.Nonempty :=
    ⟨T 0,subset_closure ⟨0,Metric.mem_closedBall_self zero_le_one,rfl⟩⟩
  obtain ⟨v,hv,hmax⟩ := hk.exists_isMaxOn nonempty continuous_norm.continuousOn
  have hm : ‖T‖ ≤ ‖v‖ := by
    refine ball_bound (norm_nonneg _) (fun u hu => hmax ?_)
    exact subset_closure ⟨u,by simpa only [Metric.mem_closedBall,dist_zero_right] using hu,rfl⟩
  have hb : K ⊆ {y | ‖T y - (‖T‖:ℂ) • y‖^2 ≤ ‖T‖^2*(‖T‖^2-‖y‖^2)} := by
    apply closure_minimal _ (isClosed_le (by fun_prop) (by fun_prop))
    rintro y ⟨u,hu,rfl⟩
    exact image_bound hp u (by simpa only [Metric.mem_closedBall,dist_zero_right] using hu)
  have hs : ‖T v - (‖T‖:ℂ) • v‖^2 ≤ 0 :=
    (show ‖T v - (‖T‖:ℂ) • v‖^2 ≤ ‖T‖^2*(‖T‖^2-‖v‖^2) from hb hv).trans
      (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
        (sub_nonpos.mpr (pow_le_pow_left₀ (norm_nonneg _) hm 2)))
  have he : T v = (‖T‖:ℂ) • v :=
    sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hs (sq_nonneg _))))
  have hv' : v ≠ 0 := norm_pos_iff.mp ((norm_pos_iff.mpr hn).trans_le hm)
  exact ⟨_,unit_norm hv',by rw [map_smul,he,smul_comm]⟩

end Critical.Modes

