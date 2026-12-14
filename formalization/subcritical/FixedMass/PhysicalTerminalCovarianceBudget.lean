import FixedMass.PhysicalTerminalCovarianceClock
import FixedMass.CovarianceClockErrorRate
import FixedMass.CovarianceCoefficient

/-! The precise clock error envelope suffices for the terminal
ordinary covariance limit on the physical cutoff filter. -/

open Filter Function MeasureTheory Set
open scoped Topology

noncomputable section
namespace FixedMass

theorem tendsto_normalized_terminalCovariance_of_clock_budget
    {strength c C M₀ : ℝ} (hStrength : 0 < strength) (hCrit : strength < lambdaCritical)
    (hc : 0 < c) (hC : 0 ≤ C) (hM₀ : 0 ≤ M₀) (p : ℕ) (b : ℝ → ℂ) (M : ℝ → ℝ)
    (hBudget : ∀ᶠ ε in cutoffFilter,
      let L := logCutoff ε
      let S := terminalPhysicalClock c ε
      0 ≤ M ε ∧ L*M ε ≤ M₀ ∧
      ‖b ε-(covarianceClockReference strength L S : ℂ)‖ ≤
        C*covarianceClockErrorRate strength p L (terminalPhysicalRadius ε)*Real.exp ((2*rgCoefficient*M ε)*S)) :
    Tendsto (fun ε ↦ b ε/(coupling strength ε : ℂ)^2) cutoffFilter
      (𝓝 ((discriminant strength)⁻¹ : ℂ)) := by
  apply tendsto_normalized_terminalCovariance_of_clock_error hStrength hCrit hc b
  let D (ε : ℝ) := C*covarianceClockErrorRate strength p (logCutoff ε) (terminalPhysicalRadius ε)
  have hD₀ := (tendsto_covarianceClockErrorRate_normalized strength p logCutoff terminalPhysicalRadius
    tendsto_logCutoff_atTop tendsto_terminalPhysicalRadius_zero).const_mul C
  rw [mul_zero] at hD₀
  have hD : Tendsto (fun ε ↦ logCutoff ε*D ε) cutoffFilter (𝓝 0) :=
    hD₀.congr fun ε ↦ by dsimp only [D]; ring
  have hκ : 0 ≤ rgCoefficient := by
    rw [rgCoefficient_eq_heatContraction]
    exact mul_nonneg (by norm_num) heatContractionConstant_pos.le
  refine tendsto_covarianceClock_error_of_budget (S := terminalPhysicalClock c) (M := M) (B := M₀) hκ hD ?_
  filter_upwards [hBudget,eventually_terminalPhysicalClock_mem hc,tendsto_logCutoff_atTop.eventually_ge_atTop (1:ℝ)]
    with ε hB hS hL
  have hL₀ : 0 ≤ logCutoff ε := zero_le_one.trans hL
  have hLog : 0 ≤ 1+Real.log (logCutoff ε) := add_nonneg zero_le_one (Real.log_nonneg hL)
  have hg : 0 ≤ strength*(logCutoff ε)^(-1/2:ℝ) := mul_nonneg hStrength.le (Real.rpow_nonneg hL₀ _)
  have hE : 0 ≤ D ε := by dsimp only [D,covarianceClockErrorRate]; positivity
  exact ⟨hL₀,hB.1,hE,hS.2,hB.2.1,hB.2.2⟩

end FixedMass
