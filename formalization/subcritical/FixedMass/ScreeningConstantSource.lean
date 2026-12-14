import FixedMass.PhysicalJumpRate
import PAM4D.TorusWardFirstMode

/-! The exact constant-mode source used to bound the solution in the
inserted-interval mean derivative, v9, §9.1. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal InnerProductSpace FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def unitTorusConstantDomain : UnitTorusDomain := by
  refine ⟨torusOperatorMode 1 0, ?_⟩
  have h : bareGreen 1 zero_lt_one (torusOperatorMode 1 0) = torusOperatorMode 1 0 := by
    have hC : 0 < (((1 : ℝ) : ℂ).re) := by norm_num
    change torusFreeResolvent ((1 : ℝ) : ℂ) hC (torusOperatorMode 1 0) = _
    rw [torusFreeResolvent_mode ((1 : ℝ) : ℂ) hC (0 : Grid 4)]
    simp [torusFreeResolventSymbol, periodicFrequency, squareSum]
  rw [← h]
  exact (bareGreen_isDomainInverse 1 zero_lt_one).inDomain _

theorem regularizedFree_unitTorusConstantDomain {m τ : ℝ} (hm : 0 < m) (hτ : 0 < τ) :
    regularizedFree m τ hm hτ unitTorusConstantDomain =
      ((m + correctionSymbol τ m : ℝ) : ℂ) • torusOperatorMode 1 0 := by
  let e := torusOperatorFourierBasis 1
  apply e.repr.injective
  ext k
  rw [regularizedFree_repr hm hτ, map_smul, lp.coeFn_smul, Pi.smul_apply]
  simp only [smul_eq_mul]
  change ((massiveFrequency m k : ℂ) + (correctionSymbol τ (massiveFrequency m k) : ℂ)) *
      e.repr (torusOperatorMode 1 0) k = ((m + correctionSymbol τ m : ℝ) : ℂ) * e.repr (torusOperatorMode 1 0) k
  by_cases hk : k = 0
  · subst k
    rw [show massiveFrequency m (0 : Grid 4) = m by simp [massiveFrequency, periodicFrequency, squareSum]]
    rw [Complex.ofReal_add]
  · rw [← torusOperatorFourierBasis_apply (L := 1) (0 : Grid 4), HilbertBasis.repr_self, lp.coeFn_single, Pi.single_eq_of_ne hk, mul_zero, mul_zero]

theorem regularizedFree_constant_factor_bound {m τ : ℝ} (hm : 0 < m) (hτ : 0 < τ) :
    0 ≤ m + correctionSymbol τ m ∧ m + correctionSymbol τ m ≤ m + τ⁻¹ := by
  have hE : 0 < Real.exp (τ * m) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hτ hm))
  have h : τ * m ≤ Real.exp (τ * m) - 1 := by linarith only [Real.add_one_le_exp (τ * m)]
  unfold correctionSymbol
  refine ⟨by positivity, add_le_add_left ?_ _⟩
  rw [div_le_iff₀ hE, ← div_eq_inv_mul, le_div_iff₀ hτ]
  simpa only [mul_comm] using h

theorem norm_restricted_regularizedFree_constant {m τ : ℝ} (hm : 0 < m) (hτ : 0 < τ)
    {E : Set UnitTorus} (hE : MeasurableSet E) :
    ‖restrictedTorusL2 E hE (regularizedFree m τ hm hτ unitTorusConstantDomain)‖ ≤
      (m + τ⁻¹) * Real.sqrt ((volume : Measure UnitTorus).real E) := by
  let v := regularizedFree m τ hm hτ unitTorusConstantDomain
  let D := m + correctionSymbol τ m
  have hv : ⇑v =ᵐ[(volume : Measure UnitTorus)] fun _ ↦ (D : ℂ) := by
    rw [show v = (D : ℂ) • torusOperatorMode 1 0 from regularizedFree_unitTorusConstantDomain hm hτ]
    filter_upwards [Lp.coeFn_smul (D : ℂ) (torusOperatorMode 1 0), torusOperatorMode_zero_coe (L := 1)] with x h₁ h₂
    rw [h₁, Pi.smul_apply, h₂, smul_eq_mul]
    norm_num
  have hR : ⇑(restrictedTorusL2 E hE v) =ᵐ[(volume : Measure UnitTorus)] E.indicator v := MemLp.coeFn_toLp _
  have hSq : ‖restrictedTorusL2 E hE v‖ ^ 2 = (volume : Measure UnitTorus).real E * D ^ 2 := by
    have hInt := integral_indicator_const (μ := (volume : Measure UnitTorus)) (D ^ 2) hE
    rw [smul_eq_mul] at hInt
    rw [← complexL2_integral_norm_sq, ← hInt]
    apply integral_congr_ae
    filter_upwards [hR, hv] with x hx hV
    rw [hx]
    by_cases h : x ∈ E
    · rw [indicator_of_mem h, indicator_of_mem h, hV, Complex.norm_real,
        Real.norm_of_nonneg (regularizedFree_constant_factor_bound hm hτ).1]
    · rw [indicator_of_not_mem h, indicator_of_not_mem h, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
  rw [← Real.sqrt_sq (norm_nonneg (restrictedTorusL2 E hE v)), hSq, Real.sqrt_mul MeasureTheory.measureReal_nonneg,
    Real.sqrt_sq (regularizedFree_constant_factor_bound hm hτ).1, mul_comm]
  exact mul_le_mul_of_nonneg_right (regularizedFree_constant_factor_bound hm hτ).2 (Real.sqrt_nonneg _)

theorem norm_regularizedFree_constant_on_scale_cube {m r : ℝ} (hm : 0 < m) (hr : 0 < r)
    (hr₁ : r ≤ 1) (z : UnitTorus) :
    ‖restrictedTorusL2 (Metric.closedBall z (r / 2)) Metric.isClosed_closedBall.measurableSet
      (regularizedFree m (r ^ 2) hm (sq_pos_of_pos hr) unitTorusConstantDomain)‖ ≤ m + 1 := by
  refine (norm_restricted_regularizedFree_constant hm (sq_pos_of_pos hr) Metric.isClosed_closedBall.measurableSet).trans ?_
  have hVol := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (unitTorus_volume_closedBall_le z (show 0 ≤ r / 2 by positivity))
  rw [ENNReal.toReal_ofReal (by positivity), show (2 * (r / 2)) ^ 4 = (r ^ 2) ^ 2 by ring] at hVol
  have hSq := Real.sqrt_le_sqrt hVol
  rw [Real.sqrt_sq (sq_nonneg r)] at hSq
  refine (mul_le_mul_of_nonneg_left hSq (by positivity)).trans ?_
  rw [add_mul, inv_mul_cancel₀ (sq_pos_of_pos hr).ne']
  exact add_le_add_right ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hr₁ 2) hm.le).trans_eq (by simp)) _

end FixedMass
