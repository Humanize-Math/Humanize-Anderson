import FixedMass.PhysicalNonlinearPointSplit
import FixedMass.PhysicalNonlinearScheduleRates
import FixedMass.PhysicalNonlinearPointTest

/-! The early half-heat test has the exact polynomial envelope
required by the actual interval and jump estimates. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1300000 in
theorem exists_physicalEarlyPointResidualTest_weighted_bound_at_clock
    {α : ℝ} (hα : 0 < α) :
    ∃ B > 0, ∀ {r₀ u v : ℝ} (hr₀ : 0 < r₀),
      let r := r₀*Real.exp u
      let hr := mul_pos hr₀ (Real.exp_pos u)
      ∀ [Fact (0 < (1:ℝ)/r)], 2*Real.sqrt α ≤ 1/r → v ≤ physicalNonlinearPointSplitTime u →
      let β : ℝ := α*r^2/2
      let hβ : 0 < β := half_pos (mul_pos hα (sq_pos_of_pos hr))
      ∀ x y z : UnitTorus,
        ‖physicalResidualTensorTest (fun _ : Unit ↦ r^6)
          (fun _ ↦ unitTorusRealHeatBump hβ 0) (fun _ ↦ unitTorusRealHeatBump hβ z)
          (fun _ ↦ β) (fun _ ↦ β) (α*cutoffTime r₀ v) (x,y)‖ ≤ (B/r^2)*coarsePolynomialWeight r x := by
  obtain ⟨B,hB,h⟩ := exists_physicalEarlyPointResidualTest_weighted_bound hα
  refine ⟨B,hB,?_⟩
  intro r₀ u v hr₀ r hr _ hPer hv β hβ x y z
  have hTime := physicalNonlinearPoint_early_heat (r₀ := r₀) hα hv
  rw [cutoffTime_eq_logRadius_sq r₀ u] at hTime
  exact h hr hPer (mul_pos hα (cutoffTime_pos hr₀ v)).le hTime x y z

end FixedMass
