import FixedMass.PhysicalHeatConnector
import FixedMass.PhysicalNonlinearSpatialWeight
import FixedMass.PhysicalCoarseDilatedHeatBounds

/-! The physical inner heat connector left from the cutoff derivative
after factoring a heat operator on each side. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal NNReal InnerProductSpace FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def physicalNonlinearInnerHeatKernel (m r α : ℝ) (x y : UnitTorus) : ℝ :=
  (physicalResidualConnector m α (r^2) (x-y)).re

theorem physicalNonlinearInnerHeatKernel_eq (m r α : ℝ) (x y : UnitTorus) :
    physicalNonlinearInnerHeatKernel m r α x y =
  (2*r^2*Real.exp (-(r^2*m)))*compactTorusHeat4 1 ((1-2*α)*r^2) (x-y)
    := by
  simp only [physicalNonlinearInnerHeatKernel,physicalResidualConnector,smoothingResidualTime,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,neg_mul]

theorem continuous_physicalNonlinearInnerHeatKernel {m r α : ℝ}
    (hr : 0 < r) (hα : 2*α < 1) :
    Continuous (uncurry (physicalNonlinearInnerHeatKernel m r α)) := by
  simp_rw [Function.uncurry_def,physicalNonlinearInnerHeatKernel_eq]
  exact continuous_const.mul ((uvCompactTorusHeat4_continuous (mul_pos (sub_pos.mpr hα) (sq_pos_of_pos hr))).comp
    (continuous_fst.sub continuous_snd))

set_option maxHeartbeats 1300000 in
theorem exists_physicalNonlinearInnerHeatKernel_exponential_le {m α : ℝ} (hm : 0 < m)
    (hα₀ : 0 ≤ α) (hα : 2*α < 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {r : ℝ} [Fact (0 < (1 : ℝ)/r)], 0 < r → r ≤ 1/2 → ∀ x y,
      |physicalNonlinearInnerHeatKernel m r α x y| ≤ B*r⁻¹^2*Real.exp (-(dist x y/r)) := by
  let t := 1-2*α
  have ht : 0 < t := sub_pos.mpr hα
  have ht₁ : t ≤ 1 := by dsimp only [t]; linarith only [hα₀]
  obtain ⟨C,hC,hHeat⟩ := exists_coarsePeriodic_heat_gaussian_bound_on_window ht ht
  refine ⟨2*C*Real.exp (2*t),by positivity,?_⟩
  intro r _ hr hr₁ x y
  let e := torusUVDilation 1 r
  let u := e.symm (x-y)
  let d := dist x y/r
  have hu : e u = x-y := e.apply_symm_apply _
  have hNorm : ‖u‖ = d := by
    apply (eq_div_iff hr.ne').2
    rw [dist_eq_norm,← hu,norm_torusUVDilation_unit hr,mul_comm]
  have hL : 2*Real.sqrt t ≤ 1/r := by
    have hS : Real.sqrt t ≤ 1 := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt ht₁
    apply (le_div_iff₀ hr).2
    nlinarith only [mul_le_mul_of_nonneg_right hS hr.le,hr₁]
  have hExp : Real.exp (-(d^2/(8*t))) ≤ Real.exp (2*t)*Real.exp (-d) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h : d-2*t ≤ d^2/(8*t) := (le_div_iff₀ (by positivity)).2 (by nlinarith only [sq_nonneg (d-4*t)])
    linarith only [h]
  have hT : (1-2*α)*r^2 = r^2*t := by dsimp only [t]; ring
  have hHK₀ : 0 ≤ compactTorusHeat4 1 ((1-2*α)*r^2) (x-y) := periodHeat4Real_nonneg _ _ _
  rw [physicalNonlinearInnerHeatKernel_eq,abs_of_nonneg (mul_nonneg (by positivity) hHK₀),hT,← hu,torusUVDilation_heat hr]
  have hMass : Real.exp (-(r^2*m)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hComp : compactTorusHeat4 (1/r) t u ≤ C*Real.exp (-(d^2/(8*t))) := by
    have h := hHeat (t := t) hL ⟨le_rfl,le_rfl⟩ u
    rwa [hNorm] at h
  have hScaled : compactTorusHeat4 (1/r) t u ≤ C*(Real.exp (2*t)*Real.exp (-d)) :=
    hComp.trans (mul_le_mul_of_nonneg_left hExp hC)
  refine (mul_le_mul (mul_le_of_le_one_right (by positivity) hMass)
    (mul_le_mul_of_nonneg_left hScaled (by positivity))
    (mul_nonneg (by positivity) (periodHeat4Real_nonneg _ _ _)) (by positivity)).trans_eq ?_
  dsimp only [d]
  simp only [div_eq_mul_inv]
  field_simp [hr.ne'] <;> ring

theorem exists_physicalNonlinearInnerHeatKernel_le {m α : ℝ} (hm : 0 < m)
    (hα₀ : 0 ≤ α) (hα : 2*α < 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {r : ℝ} [Fact (0 < (1 : ℝ)/r)], 0 < r → r ≤ 1/2 → ∀ x y,
      |physicalNonlinearInnerHeatKernel m r α x y| ≤ B*r⁻¹^2*physicalNonlinearWeight r (dist x y) := by
  obtain ⟨B,hB,hH⟩ := exists_physicalNonlinearInnerHeatKernel_exponential_le hm hα₀ hα
  refine ⟨B*16^16,by positivity,?_⟩
  intro r _ hr hr₁ x y
  let d := dist x y/r
  have hd : 0 ≤ d := div_nonneg dist_nonneg hr.le
  have hOne : 1+d ≤ 16*Real.exp (d/16) := by
    linarith only [Real.add_one_le_exp (d/16)]
  have hPow := pow_le_pow_left₀ (show 0 ≤ 1+d by positivity) hOne 16
  rw [mul_pow,← Real.exp_nat_mul,show ((16:ℕ):ℝ)*(d/16) = d by push_cast; ring] at hPow
  have he : Real.exp (-d) ≤ 16^16*physicalNonlinearWeight r (dist x y) := by
    change Real.exp (-d) ≤ 16^16 * ((1+d)^16)⁻¹
    rw [← div_eq_mul_inv]
    apply (le_div_iff₀ (by positivity)).2
    rw [Real.exp_neg,← div_eq_inv_mul]
    exact (div_le_iff₀ (Real.exp_pos _)).2 hPow
  exact (hH hr hr₁ x y).trans ((mul_le_mul_of_nonneg_left he (by positivity)).trans_eq (by ring))

end FixedMass
