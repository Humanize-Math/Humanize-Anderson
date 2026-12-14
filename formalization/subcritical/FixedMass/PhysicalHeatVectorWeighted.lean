import FixedMass.PhysicalHeatVectorTail
import FixedMass.PhysicalKernelCellPairing
import FixedMass.ScreeningWeightGeometry
import FixedMass.ScreeningWeightedInverse

/-! Uniform weighted L² control of the actual heat probes at the
screening radius. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 850000

theorem exists_norm_weighted_restricted_physicalHeatVector_le_interval {α β κ : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {r t : ℝ} (_hr : 0 < r) (ht : 0 < t), r ≤ 1 → 2 * t ≤ 1 →
      α * r ^ 2 ≤ t → t ≤ β * r ^ 2 →
      ∀ (x : UnitTorus) (S : Set UnitTorus) (hS : MeasurableSet S),
      ‖torusMultiplication (unitTorusExponentialWeight (screeningDistanceWeight x r κ))
        (restrictedTorusL2 S hS (physicalHeatVector ht x))‖ ≤
        C * r⁻¹ ^ 2 := by
  obtain ⟨A,hA,hHeat⟩ := exists_physicalHeatVector_norm_le_inverse
  let b := 2 * Real.pi * κ
  let c := 4 * Real.exp (κ + 2 * β * b ^ 2)
  let C := (c * A) / (2 * α)
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  intro r t hr ht hr₁ hTime htmin htmax x S hS
  have ht₂ : 0 < 2 * t := mul_pos (by norm_num) ht
  let H := physicalHeatVector ht x
  let H₂ := physicalHeatVector ht₂ x
  let ψ := screeningDistanceWeight x r κ
  let W := torusMultiplication (unitTorusExponentialWeight ψ)
  let F := restrictedTorusL2 S hS H
  have hF : ⇑F =ᵐ[(volume : Measure UnitTorus)] S.indicator H := MemLp.coeFn_toLp _
  have hNorm : ‖W F‖ ≤ ‖c • H₂‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [torusMultiplication_coe (unitTorusExponentialWeight ψ) F,hF,
      eventuallyEq_physicalHeatVector ht x,eventuallyEq_physicalHeatVector ht₂ x,
      Lp.coeFn_smul c H₂] with y hW hy h₁ h₂ hSc
    rw [hW,hy,hSc,Pi.smul_apply,norm_smul,Real.norm_of_nonneg hc]
    by_cases h : y ∈ S
    · rw [indicator_of_mem h,h₁,h₂]
      change ‖(Real.exp (ψ y) : ℂ) * (compactTorusHeat4 1 t (x-y) : ℂ)‖ ≤
        c * ‖(compactTorusHeat4 1 (2 * t) (x-y) : ℂ)‖
      have hPos : 0 ≤ compactTorusHeat4 1 t (x-y) := periodHeat4Real_nonneg _ _ _
      have hPos₂ : 0 ≤ compactTorusHeat4 1 (2*t) (x-y) := periodHeat4Real_nonneg _ _ _
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,
        Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg hPos,Real.norm_of_nonneg hPos₂]
      let a := dist y x
      have hDist : dist (x-y) 0 = a := by rw [← sub_self y,dist_sub_right,dist_comm]
      have hDecay := compactTorusHeat4_tail_density ht (show 0 ≤ a from dist_nonneg)
        (show a ≤ dist (x-y) 0 by rw [hDist])
      have hWeight : ψ y ≤ κ + b * (a / r) := by
        refine ((screeningDistanceWeight_bounds x y hr hr₁ hκ).2).trans_eq ?_
        dsimp only [a,b]
        field_simp [hr.ne']
        ring
      let u := t / r ^ 2
      have hu : 0 < u := div_pos ht (sq_pos_of_pos hr)
      have hu₁ : u ≤ β := (div_le_iff₀ (sq_pos_of_pos hr)).2 htmax
      have hQuad : b * (a / r) - (a / r) ^ 2 / (8 * u) ≤ 2 * u * b ^ 2 := by
        have hC : 0 < 8 * u := by positivity
        exact le_of_mul_le_mul_right (by
          rw [sub_mul,div_mul_cancel₀ _ hC.ne']
          nlinarith only [sq_nonneg (a / r - 4 * u * b)]) hC
      have hFrac : (a / r) ^ 2 / (8 * u) = a ^ 2 / (8 * t) := by
        dsimp only [u]
        field_simp [hr.ne',ht.ne']
      have hExp : Real.exp (ψ y) * Real.exp (-(a ^ 2) / (8 * t)) ≤
          Real.exp (κ + 2 * β * b ^ 2) := by
        rw [← Real.exp_add,Real.exp_le_exp,neg_div,← hFrac]
        linarith only [hWeight,hQuad,mul_le_mul_of_nonneg_right hu₁ (sq_nonneg b)]
      refine (mul_le_mul_of_nonneg_left hDecay (Real.exp_pos _).le).trans ?_
      calc
        _ = (4 * (Real.exp (ψ y) * Real.exp (-(a ^ 2) / (8 * t)))) *
            compactTorusHeat4 1 (2 * t) (x-y) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hExp (by norm_num)) hPos₂
    · rw [indicator_of_not_mem h,mul_zero,norm_zero]
      exact mul_nonneg hc (norm_nonneg _)
  calc
    _ ≤ c * ‖H₂‖ := by simpa only [norm_smul,Real.norm_of_nonneg hc] using hNorm
    _ ≤ c * (A * (2 * t)⁻¹) := mul_le_mul_of_nonneg_left (hHeat ht₂ hTime x) hc
    _ ≤ c * (A * (2 * (α * r ^ 2))⁻¹) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left htmin (by norm_num))) hA) hc
    _ = _ := by simp only [C,div_eq_mul_inv,mul_inv_rev,inv_pow]; ring

theorem exists_norm_weighted_restricted_physicalHeatVector_le {α κ : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {r : ℝ} (hr : 0 < r), r ≤ 1 → 2 * (α * r ^ 2) ≤ 1 →
      ∀ (x : UnitTorus) (S : Set UnitTorus) (hS : MeasurableSet S),
      ‖torusMultiplication (unitTorusExponentialWeight (screeningDistanceWeight x r κ))
        (restrictedTorusL2 S hS (physicalHeatVector (mul_pos hα (sq_pos_of_pos hr)) x))‖ ≤
        C * r⁻¹ ^ 2 := by
  obtain ⟨C,hC,h⟩ := exists_norm_weighted_restricted_physicalHeatVector_le_interval (β := α) hα hκ
  exact ⟨C,hC,fun hr hr₁ ht ↦ h hr (mul_pos hα (sq_pos_of_pos hr)) hr₁ ht le_rfl le_rfl⟩

end FixedMass
