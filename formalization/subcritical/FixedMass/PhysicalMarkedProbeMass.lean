import FixedMass.PhysicalNonlinearPointResmoothing
import FixedMass.PhysicalNonlinearPointTest
import FixedMass.PhysicalMarkedMiddleChain

/-! Under the residual heat probability, a source-scale exponential
separation costs one source volume divided by the outer heat volume. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1300000 in
theorem exists_integral_physicalHeatProbe_exp_distance_le
    {α γ : ℝ} (hα : 0 < α) (hα' : 2*α < 1) (hγ : 0 < γ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {r ρ : ℝ}, 0 < r → 0 < ρ → r ≤ 1/2 → ρ ≤ r/2 →
      ∀ x y : UnitTorus, let s := α*(r^2-ρ^2);
      (∫ p : UnitTorus × UnitTorus, Real.exp (-γ*(dist p.1 p.2/ρ))
        ∂(physicalHeatProbeMeasure s x).prod (physicalHeatProbeMeasure s y)) ≤ B*(ρ/r)^4 := by
  obtain ⟨A,hA,hHeat⟩ := exists_unitTorusRealHeatBump_dilated_weighted_bound (half_pos hα) hα
  obtain ⟨D,hD,hIntegral⟩ := exists_unitTorus_integral_exp_distance_le_all_scales hγ
  refine ⟨A*D,mul_nonneg hA hD,?_⟩
  intro r ρ hr hρ hrHalf hρr x y s
  letI : Fact (0 < (1:ℝ)/r) := ⟨one_div_pos.mpr hr⟩
  have hL : 2*Real.sqrt α ≤ 1/r := by
    have hα₁ : α ≤ 1 := by linarith only [hα']
    have hS : Real.sqrt α ≤ 1 := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hα₁
    apply (le_div_iff₀ hr).2
    nlinarith only [mul_le_mul_of_nonneg_right hS hr.le,hrHalf]
  let t := α*(1-(ρ/r)^2)
  have htEq : s = r^2*t := by
    dsimp only [s,t]
    field_simp [hr.ne'] <;> ring
  have htBand : t ∈ Icc (α/2) α := by
    have hq : 0 ≤ ρ/r := div_nonneg hρ.le hr.le
    have hq' : ρ/r ≤ 1/2 := (div_le_iff₀ hr).2 (by linarith only [hρr])
    have hprod := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq hq' 2) hα.le
    have h₀ := mul_nonneg hα.le (sq_nonneg (ρ/r))
    constructor <;> dsimp only [t] <;> nlinarith only [hprod,h₀,hα]
  have hs : 0 < s := by
    rw [htEq]
    exact mul_pos (sq_pos_of_pos hr) ((half_pos hα).trans_le htBand.1)
  let μx := physicalHeatProbeMeasure s x
  let μy := physicalHeatProbeMeasure s y
  letI : IsProbabilityMeasure μx := physicalHeatProbeMeasure_isProbability hs x
  letI : IsProbabilityMeasure μy := physicalHeatProbeMeasure_isProbability hs y
  let w (p : UnitTorus × UnitTorus) := Real.exp (-γ*(dist p.1 p.2/ρ))
  have hW : Continuous w := by unfold w; fun_prop
  have hWI : Integrable w (μx.prod μy) := hW.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hK (z : UnitTorus) : compactTorusHeat4 1 s (y-z) ≤ A*r⁻¹^4 := by
    have h := hHeat hr hL htBand y z
    change |compactTorusHeat4 1 (r^2*t) (y-z)| ≤ _ at h
    have h₀ : 0 ≤ compactTorusHeat4 1 s (y-z) := periodHeat4Real_nonneg _ _ _
    rw [← htEq,abs_of_nonneg h₀] at h
    exact h.trans (mul_le_of_le_one_right (by positivity) (coarsePolynomialWeight_le_one _))
  have hJ (u : UnitTorus) : (∫ z, w (u,z) ∂μy) ≤ (A*r⁻¹^4)*(D*ρ^4) := by
    let g (z : UnitTorus) := compactTorusHeat4 1 s (y-z)
    have hg : Continuous g := (uvCompactTorusHeat4_continuous hs).comp (continuous_const.sub continuous_id)
    have hg₀ (z : UnitTorus) : 0 ≤ g z := periodHeat4Real_nonneg _ _ _
    have hw : Continuous (fun z : UnitTorus => w (u,z)) := hW.comp (continuous_const.prodMk continuous_id)
    change (∫ z,w (u,z) ∂volume.withDensity (fun z => ENNReal.ofReal (g z))) ≤ _
    rw [integral_withDensity_eq_integral_toReal_smul hg.measurable.ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp_rw [ENNReal.toReal_ofReal (hg₀ _),smul_eq_mul]
    refine (integral_mono ((hg.mul hw).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      ((continuous_const.mul hw).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (fun z => mul_le_mul_of_nonneg_right (hK z) (Real.exp_nonneg _))).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hIntegral hρ u) (by positivity)
  change (∫ p,w p ∂μx.prod μy) ≤ _
  rw [integral_prod _ hWI]
  refine (integral_mono hWI.integral_prod_left (integrable_const _) hJ).trans_eq ?_
  rw [integral_const,measureReal_univ_eq_one,one_smul,div_pow,div_eq_mul_inv]
  ring

end FixedMass
