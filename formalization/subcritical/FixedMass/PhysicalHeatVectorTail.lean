import FixedMass.PhysicalHeatKernelForm
import FixedMass.PhysicalInverseLocal
import PAM4D.CompactHeatTail

/-! L² tails for the actual physical heat vectors. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 850000

theorem norm_restricted_physicalHeatVector_le_tail {t a : ℝ} (ht : 0 < t) (ha : 0 ≤ a)
    (x : UnitTorus) {S : Set UnitTorus} (hS : MeasurableSet S)
    (hFar : ∀ y ∈ S, a ≤ dist y x) :
    ‖restrictedTorusL2 S hS (physicalHeatVector ht x)‖ ≤
      (4 * Real.exp (-(a ^ 2) / (8 * t))) * ‖physicalHeatVector (mul_pos (by norm_num : 0 < (2 : ℝ)) ht) x‖ := by
  let c := 4 * Real.exp (-(a ^ 2) / (8 * t))
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  have ht₂ : 0 < 2 * t := mul_pos (by norm_num) ht
  let H := physicalHeatVector ht x
  let H₂ := physicalHeatVector ht₂ x
  have hS_coe : ⇑(restrictedTorusL2 S hS H) =ᵐ[(volume : Measure UnitTorus)] S.indicator H :=
    MemLp.coeFn_toLp _
  have hNorm : ‖restrictedTorusL2 S hS H‖ ≤ ‖c • H₂‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hS_coe, eventuallyEq_physicalHeatVector ht x,
      eventuallyEq_physicalHeatVector ht₂ x,Lp.coeFn_smul c H₂] with y hInd h₁ h₂ hSc
    rw [hInd, hSc, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hc]
    by_cases hy : y ∈ S
    · rw [indicator_of_mem hy, h₁,h₂]
      change ‖(compactTorusHeat4 1 t (x-y) : ℂ)‖ ≤
        c * ‖(compactTorusHeat4 1 (2 * t) (x-y) : ℂ)‖
      have hPos : 0 ≤ compactTorusHeat4 1 t (x-y) := periodHeat4Real_nonneg _ _ _
      have hPos₂ : 0 ≤ compactTorusHeat4 1 (2 * t) (x-y) := periodHeat4Real_nonneg _ _ _
      rw [Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hPos, Real.norm_of_nonneg hPos₂]
      have hDist : dist (x-y) 0 = dist y x := by
        rw [← sub_self y, dist_sub_right, dist_comm]
      exact compactTorusHeat4_tail_density ht ha (by rw [hDist]; exact hFar y hy)
    · rw [indicator_of_not_mem hy, norm_zero]
      exact mul_nonneg hc (norm_nonneg _)
  simpa only [norm_smul, Real.norm_of_nonneg hc] using hNorm

end FixedMass
