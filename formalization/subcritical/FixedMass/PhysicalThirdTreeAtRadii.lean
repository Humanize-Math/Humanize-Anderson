import FixedMass.PhysicalThirdDefectSourceClockBound

/-! The free third profile at a common observation radius, including
the case where an observation coincides with a screening jump. -/

open Function MeasureTheory PAM4D
open scoped FixedMass Classical

noncomputable section
namespace FixedMass

local instance physicalThirdTreeAtRadiiUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem integrable_physicalThirdTree_atRadii {α r R : ℝ} (hα : 0 < α) (hr : 0 < r) (hR : 0 < R) :
    Integrable (physicalThirdTreeAtHeat (α*R^2) (r^2)) := by
  have h := (integrable_physicalThirdTree_clock hr (mul_pos hα (sq_pos_of_pos hR)) 0).1
  simpa only [cutoffTime, mul_zero,Real.exp_zero,mul_one] using h

set_option maxHeartbeats 1300000 in
theorem exists_physicalThirdTree_atRadii_norm_le {α : ℝ} (hα : 0 < α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {r R : ℝ}, 0 < r → r ≤ R →
      ordinaryCumulantNorm 3 R (physicalThirdTreeAtHeat (α*R^2) (r^2)) ≤ C := by
  obtain ⟨A,hA,hLocal⟩ := exists_physicalThirdTree_bounds hα
  obtain ⟨B,hB,hClock⟩ := exists_physicalThirdTree_clockBounds hα
  refine ⟨max A B,hA.trans (le_max_left _ _),?_⟩
  intro r R hr hrR
  rcases hrR.lt_or_eq with hLt | hEq
  · have hR : 0 < R := hr.trans hLt
    let T := Real.log (R/r)
    have hT : 0 < T := Real.log_pos ((lt_div_iff₀ hr).2 (by simpa only [one_mul] using hLt))
    have hRadius : Real.exp T*r = R := by
      rw [show Real.exp T = R/r from Real.exp_log (div_pos hR hr),div_mul_cancel₀ _ hr.ne']
    have hh := hClock hr (s := 0) hT
    have hτ : cutoffTime r 0 = r^2 := by simp only [cutoffTime,mul_zero,Real.exp_zero,mul_one]
    have hT' : cutoffTime r T = R^2 := (cutoffTime_eq_clockRadius_sq r T).trans (congrArg (·^2) hRadius)
    dsimp only at hh
    rw [hRadius,hτ,hT'] at hh
    refine (le_add_of_nonneg_right (scaledCumulantNorm_nonneg hR (4-2*(3:ℤ)) _)).trans (hh.trans ?_)
    exact (mul_le_of_le_one_right hB (Real.exp_le_one_iff.mpr (by linarith only [hT]))).trans (le_max_right _ _)
  · subst R
    exact (le_add_of_nonneg_right (scaledCumulantNorm_nonneg hr (4-2*(3:ℤ)) _)).trans
      ((hLocal hr).trans (le_max_left _ _))

end FixedMass
