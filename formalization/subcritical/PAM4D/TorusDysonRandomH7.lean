import PAM4D.TorusDysonRandomTime
import PAM4D.TorusTimeH7Element
import PAM4D.TorusDysonH7Residual

/-! Measurable H⁻⁷ elements of the literal compact time-cutoff Dyson
kernels, with the same Fourier coordinates as the residual estimate. -/

open Filter Function MeasureTheory Set VectorFourier
open scoped BigOperators ENNReal ContinuousMap FourierTransform

noncomputable section

namespace PAM4D

variable {Ω : Type*} [MeasurableSpace Ω] {L : ℝ} [Fact (0 < L)]

def compactTorusDysonTimeH5 (hL : 1 ≤ L) (U : C(PAMTorus L, ℂ)) (χ : ℝ → ℂ) (t : ℝ) :
    TorusOperatorH5 :=
  χ t • torusOperatorKernelH5 hL (compactTorusContinuousDyson U t)

theorem compactTorusDysonTimeH5_joint_stronglyMeasurable (hL : 1 ≤ L)
    {A : Ω → C(PAMTorus L, ℂ)} (hA : StronglyMeasurable A) {χ : ℝ → ℂ} (hχ : Continuous χ) :
    StronglyMeasurable (fun z : Ω × ℝ => compactTorusDysonTimeH5 hL (A z.1) χ z.2) :=
  (hχ.stronglyMeasurable.comp_measurable measurable_snd).smul
    ((continuous_torusOperatorKernelH5 hL).comp_stronglyMeasurable
      (compactTorusContinuousDyson_joint_stronglyMeasurable A hA))

theorem compactTorusDysonTimeH5_stronglyMeasurable (hL : 1 ≤ L)
    (U : C(PAMTorus L, ℂ)) {χ : ℝ → ℂ} (hχ : Continuous χ) :
    StronglyMeasurable (compactTorusDysonTimeH5 hL U χ) :=
  hχ.stronglyMeasurable.smul ((continuous_torusOperatorKernelH5 hL).comp_stronglyMeasurable
    (compactTorusDysonOperatorPositive_stronglyMeasurable U.continuous.measurable
      (norm_nonneg U) (fun x => U.norm_coe_le_norm x)))

theorem compactTorusDysonTimeH5_integrable (hL : 1 ≤ L)
    (U : C(PAMTorus L, ℂ)) {χ : ℝ → ℂ} (hχ : Continuous χ) (hSupp : HasCompactSupport χ) :
    Integrable (compactTorusDysonTimeH5 hL U χ) := by
  obtain ⟨R, hR, hSupport⟩ := hSupp.exists_pos_le_norm
  obtain ⟨D,hD,hNorm⟩ := torusOperatorKernelH5_norm_le
  let C := (D * L ^ 2) * Real.exp (‖U‖ * R)
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg hD (sq_nonneg _)) (Real.exp_nonneg _)
  refine ((hχ.integrable_of_hasCompactSupport hSupp).norm.const_mul C).mono'
    (compactTorusDysonTimeH5_stronglyMeasurable hL U hχ).aestronglyMeasurable
    (.of_forall fun t => ?_)
  by_cases hRt : R ≤ ‖t‖
  · simp [compactTorusDysonTimeH5, hSupport t hRt]
  have hOp : ‖compactTorusContinuousDyson U t‖ ≤ Real.exp (‖U‖ * R) := by
    unfold compactTorusContinuousDyson compactTorusDysonOperatorPositive
    split_ifs with ht
    · refine (compactTorusDysonOperator_norm_le U.continuous.measurable (norm_nonneg U)
          (fun x => U.norm_coe_le_norm x) ht).trans (Real.exp_le_exp.mpr ?_)
      exact mul_le_mul_of_nonneg_left ((le_abs_self t).trans
        (le_of_lt (by simpa only [Real.norm_eq_abs] using lt_of_not_ge hRt))) (norm_nonneg _)
    · simpa only [norm_zero] using Real.exp_nonneg (‖U‖ * R)
  rw [compactTorusDysonTimeH5, norm_smul, mul_comm C]
  exact mul_le_mul_of_nonneg_left ((hNorm L hL _).trans
    (mul_le_mul_of_nonneg_left hOp (mul_nonneg hD (sq_nonneg _)))) (norm_nonneg _)

def compactTorusDysonH7Element (hL : 1 ≤ L) (U : C(PAMTorus L, ℂ)) {χ : ℝ → ℂ}
    (hχ : Continuous χ) (hSupp : HasCompactSupport χ) : Lp ℂ 2 torusResidualFrequencyMeasure :=
  (torusTimeH7Coord_memLp L (compactTorusDysonTimeH5_stronglyMeasurable hL U hχ)
    (compactTorusDysonTimeH5_integrable hL U hχ hSupp)).toLp
    (torusTimeH7Coord L (compactTorusDysonTimeH5 hL U χ))

theorem compactTorusDysonH7Element_family_measurable (hL : 1 ≤ L)
    {A : Ω → C(PAMTorus L, ℂ)} (hA : StronglyMeasurable A) {χ : ℝ → ℂ}
    (hχ : Continuous χ) (hSupp : HasCompactSupport χ) :
    @Measurable Ω (Lp ℂ 2 torusResidualFrequencyMeasure) _ (borel _)
      (fun ω => compactTorusDysonH7Element hL (A ω) hχ hSupp) :=
  torusTimeH7Element_family_measurable L (compactTorusDysonTimeH5_joint_stronglyMeasurable hL hA hχ)
    (fun ω => compactTorusDysonTimeH5_integrable hL (A ω) hχ hSupp)

/-- The realization uses the Fourier coordinates of the physical
residual theorem with any bound for the continuous sample. -/
theorem compactTorusDysonH7Element_coe (hL : 1 ≤ L) (U : C(PAMTorus L, ℂ))
    {χ : ℝ → ℂ} (hχ : Continuous χ) (hSupp : HasCompactSupport χ)
    {M : ℝ} (hM : 0 ≤ M) (hUM : ∀ x, ‖U x‖ ≤ M) :
    (compactTorusDysonH7Element hL U hχ hSupp : TorusResidualFrequency → ℂ) =ᵐ[torusResidualFrequencyMeasure]
      compactTorusDysonLocalizedH7Coord hL U hM hUM χ := by
  have hEq : compactTorusContinuousDyson U =
      compactTorusDysonOperatorPositive U.continuous.measurable hM hUM := by
    funext t
    unfold compactTorusContinuousDyson compactTorusDysonOperatorPositive
    split_ifs with ht
    · ext f : 1
      apply Lp.ext
      filter_upwards [compactTorusDysonOperator_coe U.continuous.measurable (norm_nonneg U)
        (fun x => U.norm_coe_le_norm x) ht f,
        compactTorusDysonOperator_coe U.continuous.measurable hM hUM ht f] with x hx hy
      exact hx.trans hy.symm
    · rfl
  have h := (torusTimeH7Coord_memLp L (compactTorusDysonTimeH5_stronglyMeasurable hL U hχ)
    (compactTorusDysonTimeH5_integrable hL U hχ hSupp)).coeFn_toLp
  simpa only [compactTorusDysonH7Element, torusTimeH7Coord, compactTorusDysonTimeH5, hEq,
    compactTorusDysonLocalizedH7Coord] using h

end PAM4D
