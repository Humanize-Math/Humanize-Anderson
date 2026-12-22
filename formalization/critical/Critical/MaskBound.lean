import Critical.GapPartition
import Critical.TopMode

/-!
# Mask bounds on the insertion operators

Real quadratic forms between zero and the identity give positive
contractions on the complex Hilbert space. An arbitrary bounded
smearing map is allowed on both sides of the mask, paired with its
adjoint as in (T:mask).
-/
noncomputable section
namespace Critical.Screen.Mask
open PAM4D FixedMass
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 600000

variable {K : UnitTorusOperator} (h : Mask K)
include h

theorem positive : K.IsPositive := by
  apply (ContinuousLinearMap.isPositive_iff_complex K).mpr
  intro u
  change ((⟪K u,u⟫_ℂ).re:ℂ) = ⟪K u,u⟫_ℂ ∧ 0 ≤ (⟪K u,u⟫_ℂ).re
  rw [← inner_conj_symm,Complex.conj_eq_iff_im.mpr (h.real u)]
  exact ⟨Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr (h.real u)),h.nonneg u⟩

theorem symmetric (u v : UnitTorusL2) : ⟪K u,v⟫_ℂ = ⟪u,K v⟫_ℂ :=
  (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp h.positive.isSelfAdjoint).apply_clm u v

theorem norm_le : ‖K‖ ≤ 1 := by
  have hb : ‖K‖ ≤ Real.sqrt ‖K‖ := by
    refine K.opNorm_le_bound (Real.sqrt_nonneg _) (fun u => ?_)
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt (norm_nonneg _)]
    refine (Modes.square_bound h.positive u).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [h.symmetric]
    exact h.upper u
  have hs := pow_le_pow_left₀ (norm_nonneg _) hb 2
  rw [Real.sq_sqrt (norm_nonneg _)] at hs
  nlinarith only [hs]

theorem correction_symmetric (M t : ℝ) (Φ : UnitTorusOperator) (u v : UnitTorusL2) :
    ⟪correction M t Φ K u,v⟫_ℂ = ⟪u,correction M t Φ K v⟫_ℂ := by
  simp only [correction,ContinuousLinearMap.smul_apply,inner_smul_left,inner_smul_right,
    Complex.conj_ofReal,ContinuousLinearMap.mul_apply,ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_right,h.symmetric]

theorem correction_norm (M t : ℝ) (Φ : UnitTorusOperator) :
    ‖correction M t Φ K‖ ≤ |M/t| * ‖Φ‖^2 := by
  have ha : ‖Φ.adjoint * K‖ ≤ ‖Φ‖ :=
    (norm_mul_le Φ.adjoint K).trans
      ((mul_le_of_le_one_right (norm_nonneg _) h.norm_le).trans_eq
        (ContinuousLinearMap.adjoint.norm_map Φ))
  have hb : ‖Φ.adjoint * K * Φ‖ ≤ ‖Φ‖^2 :=
    (norm_mul_le _ Φ).trans ((mul_le_mul_of_nonneg_right ha (norm_nonneg Φ)).trans_eq (sq _).symm)
  have hc : ‖((M/t:ℝ):ℂ)‖ = |M/t| := (Complex.norm_real _).trans (Real.norm_eq_abs _)
  exact (norm_smul_le ((M/t:ℝ):ℂ) (Φ.adjoint * K * Φ)).trans
    (mul_le_mul hc.le hb (norm_nonneg _) (abs_nonneg _))

end Critical.Screen.Mask

