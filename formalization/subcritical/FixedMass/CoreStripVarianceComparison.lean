import Mathlib.Probability.Variance
import PAM4D.L2ProductMarginal

/-! Variance transport between the full centered statistic and its
interior part in the §5.1 decomposition. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory

noncomputable section
namespace FixedMass

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
private theorem sqrt_variance_eq_norm_toLp_of_centered {X : Ω → ℝ}
    (hX : MemLp X 2 μ) (hc : (∫ ω, X ω ∂μ) = 0) :
    Real.sqrt (variance X μ) = ‖hX.toLp X‖ := by
  have hEq : variance X μ = ‖hX.toLp X‖ ^ 2 := by
    rw [variance_of_integral_eq_zero hX.aestronglyMeasurable.aemeasurable hc,
      realL2_norm_sq_eq_integral]
    exact integral_congr_ae (hX.coeFn_toLp.symm.mono fun ω hω ↦
      congrArg (fun a : ℝ ↦ a ^ 2) hω)
  rw [hEq, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]

/-- In the centered decomposition, the difference between the standard
deviations of the full statistic and the interior statistic is bounded by
the strip standard deviation and the size of the localization error. -/
theorem abs_sqrt_variance_core_sub_le
    (T B E : Ω → ℝ) (hT : MemLp T 2 μ) (hB : MemLp B 2 μ) (hE : MemLp E 2 μ)
    (hcT : (∫ ω, T ω ∂μ) = 0) (hcB : (∫ ω, B ω ∂μ) = 0) (hcE : (∫ ω, E ω ∂μ) = 0)
    {d : ℝ} (hd : 0 ≤ d) (hErr : ∀ᵐ ω ∂μ, |E ω| ≤ d) :
    |Real.sqrt (variance (T + B + E) μ) - Real.sqrt (variance T μ)| ≤
      Real.sqrt (variance B μ) + d := by
  have hiT := hT.integrable one_le_two
  have hiB := hB.integrable one_le_two
  have hiE := hE.integrable one_le_two
  have hc : (∫ ω, (T + B + E) ω ∂μ) = 0 := by
    rw [integral_add' (hiT.add hiB) hiE, integral_add' hiT hiB, hcT, hcB, hcE, add_zero, add_zero]
  have hdE : ‖hE.toLp E‖ ≤ d := by
    apply (sq_le_sq₀ (norm_nonneg _) hd).mp
    rw [realL2_norm_sq_eq_integral]
    have hBound : ∀ᵐ ω ∂μ, (hE.toLp E) ω ^ 2 ≤ d ^ 2 := by
      filter_upwards [hE.coeFn_toLp,hErr] with ω hω hError
      rw [hω, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hError 2
    have hi : Integrable (fun ω ↦ (hE.toLp E) ω ^ 2) μ := (Lp.memLp (hE.toLp E)).integrable_sq
    simpa using integral_mono_ae hi (integrable_const (d ^ 2)) hBound
  rw [sqrt_variance_eq_norm_toLp_of_centered ((hT.add hB).add hE) hc,
    sqrt_variance_eq_norm_toLp_of_centered hT hcT,
    sqrt_variance_eq_norm_toLp_of_centered hB hcB, MemLp.toLp_add, MemLp.toLp_add]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [show hT.toLp T + hB.toLp B + hE.toLp E - hT.toLp T = hB.toLp B + hE.toLp E by abel]
  exact (norm_add_le _ _).trans (add_le_add_left hdE _)

end FixedMass
