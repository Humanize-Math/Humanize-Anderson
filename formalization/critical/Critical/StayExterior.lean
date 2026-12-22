import Critical.Effective
import Critical.PhysicalStay

/-!
# Removing the exterior half-heat factors in T:stay

The weighted Fourier sum already available for a real probe controls
the heat error in L². The final estimate is for a complex entry and
requires no symmetry or positivity of the operator between the heats.
-/
noncomputable section
namespace Critical.Trajectory.FirstContact
open FixedMass PAM4D RealAxis RealAxis.HeatSymbol
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

variable (a : HeatSymbol) (s : ℝ)

theorem half_symm (u v : UnitTorusL2) :
    ⟪a.halfHeat s u,v⟫_ℂ = ⟪u,a.halfHeat s v⟫_ℂ := by
  let e := (torusOperatorFourierBasis 1).repr
  rw [← e.inner_map_map (a.halfHeat s u),← e.inner_map_map u,lp.inner_eq_tsum,lp.inner_eq_tsum]
  refine tsum_congr fun k => ?_
  change ⟪e (a.halfHeat s u) k,e v k⟫_ℂ = ⟪e u k,e (a.halfHeat s v) k⟫_ℂ
  simp only [e,halfHeat,torusFourierMultiplier_repr,← smul_eq_mul,inner_smul_right,
    inner_smul_left,Complex.conj_ofReal]

theorem half_contract (f : UnitTorusL2) : ‖a.halfHeat s f‖ ≤ ‖f‖ := by
  have hc : ‖a.halfHeat s‖ ≤ 1 := by
    unfold halfHeat
    exact torusFourierMultiplier_norm_le _ _ _
  exact ((a.halfHeat s).le_opNorm f).trans (mul_le_of_le_one_left (norm_nonneg _) hc)

private theorem half_factor (k : Grid 4) :
    ‖1 - (freeHeatSymbol (time s/2) (a.ω k) : ℂ)‖ ≤ time s * (1 + frequency k)^8 := by
  have ht := time_pos s
  have hp := sub_nonneg.mpr (freeHeatSymbol_le_one (half_pos ht).le (a.pos k).le)
  rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_of_nonneg hp]
  have hk : 0 ≤ frequency k := Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc
    _ ≤ time s/2 * a.ω k := by
      unfold freeHeatSymbol
      linarith only [Real.add_one_le_exp (-(time s/2)*a.ω k)]
    _ ≤ time s * (1 + frequency k) := by
      rw [div_mul_eq_mul_div,mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith only [a.upper k]) ht.le
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (le_self_pow₀ (le_add_of_nonneg_right hk) (by decide : 8 ≠ 0)) ht.le

theorem half_error {f : UnitTorusL2} (hf : RealProbe f) :
    ‖f - a.halfHeat s f‖ ≤ time s * weight f := by
  let e := torusOperatorFourierBasis 1
  apply (e.hasSum_repr (f-a.halfHeat s f)).norm_le_of_bounded (hf.2.hasSum.mul_left (time s))
  intro k
  rw [norm_smul,e.orthonormal.norm_eq_one,mul_one]
  unfold e
  rw [map_sub,lp.coeFn_sub,Pi.sub_apply,halfHeat,torusFourierMultiplier_repr,
    ← one_sub_mul,norm_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (half_factor a s k) (norm_nonneg _)

theorem entry_error {f : UnitTorusL2} (hf : RealProbe f) (X : UnitTorusOperator) :
    ‖⟪f,X f⟫_ℂ - ⟪f,(a.halfHeat s * X * a.halfHeat s) f⟫_ℂ‖ ≤
      2*‖f‖*weight f*time s*‖X‖ := by
  let u := a.halfHeat s f
  have he : ‖f-u‖ ≤ time s * weight f := half_error a s hf
  have hc : ‖u‖ ≤ ‖f‖ := half_contract a s f
  have h₁ : ‖⟪f-u,X f⟫_ℂ‖ ≤ time s * weight f * (‖X‖ * ‖f‖) :=
    (norm_inner_le_norm _ _).trans (mul_le_mul he (X.le_opNorm _) (norm_nonneg _)
      ((norm_nonneg _).trans he))
  have h₂ : ‖⟪u,X (f-u)⟫_ℂ‖ ≤ ‖f‖ * (‖X‖ * (time s * weight f)) :=
    (norm_inner_le_norm _ _).trans (mul_le_mul hc
      ((X.le_opNorm _).trans (mul_le_mul_of_nonneg_left he (norm_nonneg _)))
      (norm_nonneg _) (norm_nonneg _))
  have hdiff : ⟪f,X f⟫_ℂ - ⟪f,(a.halfHeat s * X * a.halfHeat s) f⟫_ℂ =
      ⟪f-u,X f⟫_ℂ + ⟪u,X (f-u)⟫_ℂ := by
    change ⟪f,X f⟫_ℂ - ⟪f,a.halfHeat s (X u)⟫_ℂ = _
    rw [← half_symm a s,inner_sub_left,map_sub,inner_sub_right]
    unfold u
    abel
  rw [hdiff]
  exact (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

end Critical.Trajectory.FirstContact

