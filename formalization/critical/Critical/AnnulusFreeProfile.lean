import Critical.AnnulusFreeLattice
import FixedMass.RareHeatCommutator
import FixedMass.PhysicalCoarseDilatedHeatBounds

/-! Gaussian decay on the difference of the two sampling points.
The constants are independent of their common translation. -/
noncomputable section
namespace Critical.Tangent.FreeSum.Weight
open PAM4D FixedMass MeasureTheory
open scoped ENNReal FixedMass InnerProductSpace ComplexConjugate
local instance annularMeshProfileFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 440000

theorem heat_pair {t : ℝ} (ht : 0 < t) (x y : UnitTorus) :
    ⟪physicalHeatVector ht x,physicalHeatVector ht y⟫_ℂ =
    (compactTorusHeat4 1 (t+t) (x-y) : ℂ) := by
  have he := congrArg Complex.ofReal (compactTorusHeat4_semigroup 1 ht ht x y)
  rw [← integral_complex_ofReal] at he
  rw [L2.inner_def,← he]
  apply integral_congr_ae
  filter_upwards [eventuallyEq_physicalHeatVector ht x,eventuallyEq_physicalHeatVector ht y]
    with z hx hy
  rw [hx,hy,RCLike.inner_apply,torusHeatKernel,torusHeatKernel,Complex.ofReal_mul]
  change (compactTorusHeat4 1 t (y-z) : ℂ) * star (compactTorusHeat4 1 t (x-z) : ℂ) = _
  rw [Complex.star_def,Complex.conj_ofReal,show z-y = -(y-z) by abel,
      compactTorusHeat4_even,mul_comm]

theorem gram_kernel : ∃ K : ℝ, 0 ≤ K ∧ ∀ {r : ℝ} (hr : 0 < r), r ≤ 1 →
    ∀ x y : UnitTorus,
      let ht : 0 < r^2/128 := by positivity
      ‖⟪physicalHeatVector ht x,physicalHeatVector ht y⟫_ℂ‖ ≤
        (K/(r^4)) * coarsePolynomialWeight r (x-y) := by
  obtain ⟨C,hC,hc⟩ := exists_physicalHeatVector_norm_le_inverse
  obtain ⟨B,hB,hb⟩ := exists_coarseGaussian_le_polynomial (show (0:ℝ) < 1/128 by norm_num)
  refine ⟨4*(64*C)^2*B,by positivity,?_⟩
  intro r hr hr' x y ht
  let t := r^2/64
  have ht₀ : 0 < t := by unfold t; positivity
  have ht₁ : t ≤ 1 := by unfold t; nlinarith
  let D := ‖x-y‖/r
  have he : compactTorusHeat4 1 (2*t) (x-y) ≤ (C*t⁻¹)^2 := by
    have hu := (norm_inner_le_norm (𝕜 := ℂ) (physicalHeatVector ht₀ x)
      (physicalHeatVector ht₀ y)).trans (mul_le_mul (hc ht₀ ht₁ x)
        (hc ht₀ ht₁ y) (norm_nonneg _) (by positivity))
    rw [heat_pair,Complex.norm_real,Real.norm_eq_abs,← two_mul,← sq] at hu
    exact (le_abs_self _).trans hu
  have hw := compactUnitHeat_weight_le_doubled
    (β:=16*D) (show (0:ℝ) < 1/64 by norm_num) hr (x-y)
  rw [dist_zero_right,show 1/64*r^2 = t by unfold t; ring,
    show 16*D*(‖x-y‖/r) = 8*D^2+8*D^2 by unfold D; ring,
    show 2*(1/64)*(16*D)^2 = 8*D^2 by ring,Real.exp_add] at hw
  have hh : compactTorusHeat4 1 t (x-y) ≤ 4*(C*t⁻¹)^2*Real.exp (-(8*D^2)) := by
    apply le_of_mul_le_mul_right _ (Real.exp_pos (8*D^2))
    rw [Real.exp_neg,mul_assoc,inv_mul_cancel₀ (Real.exp_pos _).ne',mul_one]
    apply le_of_mul_le_mul_right _ (Real.exp_pos (8*D^2))
    rw [mul_assoc]
    exact hw.trans ((mul_le_mul_of_nonneg_left he (by positivity)).trans_eq (by ring))
  have hs : Real.exp (-(8*D^2)) ≤ B*coarsePolynomialWeight r (x-y) := by
    rw [show 8*D^2 = D^2/(16*(1/128)) by ring]
    exact hb D
  rw [heat_pair,Complex.norm_real,Real.norm_eq_abs,
    show r^2/128+r^2/128=t by unfold t; ring,abs_of_nonneg (show 0 ≤ compactTorusHeat4 1 t (x-y) from ENNReal.toReal_nonneg)]
  exact hh.trans ((mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq
    (by unfold t; field_simp; ring))

end Critical.Tangent.FreeSum.Weight
