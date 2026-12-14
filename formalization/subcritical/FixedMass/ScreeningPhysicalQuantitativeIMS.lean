import FixedMass.ScreeningCorrectionKernel

/-! Pointwise geometric criteria for the actual physical IMS error. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ComplexConjugate ContDiff ContinuousMap ENNReal InnerProductSpace FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 600000

theorem screeningGradientError_le_of_pointwise {J : Type*} (s : Finset J)
    (χ : J → C(UnitTorus, ℂ)) (hχ : ∀ j, ContDiff ℝ ∞ (fun x => χ j (torusProjection4 1 x)))
    {E : ℝ} (hPoint : ∀ x : UnitTorus, ∑ j ∈ s, ∑ i : Fin 4, ‖unitCutoffJet (χ j) i 1 x‖ ^ 2 ≤ E)
    (u : UnitTorusL2) : screeningGradientError s χ hχ u ≤ E * ‖u‖ ^ 2 := by
  let F (j : J) (i : Fin 4) (x : UnitTorus) := ‖unitCutoffJet (χ j) i 1 x‖ ^ 2 * ‖u x‖ ^ 2
  have hu : Integrable (fun x : UnitTorus => ‖u x‖ ^ 2) := (Lp.memLp u).integrable_norm_pow (p := 2) (by decide)
  have huM : Measurable (fun x : UnitTorus => ‖u x‖ ^ 2) := (Lp.stronglyMeasurable u).measurable.norm.pow_const _
  have hF (j : J) (i : Fin 4) : Integrable (F j i) := by
    obtain ⟨B,hB⟩ := bounded_unitCutoffJet (χ j) (hχ j) i 1
    have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB 0)
    have hFM : Measurable (F j i) :=
      ((measurable_unitCutoffJet (χ j) (hχ j) i 1).norm.pow_const 2).mul huM
    refine (hu.const_mul (B ^ 2)).mono' hFM.aestronglyMeasurable (.of_forall fun x => ?_)
    have hNon : 0 ≤ F j i x := mul_nonneg (sq_nonneg _) (sq_nonneg _)
    rw [Real.norm_of_nonneg hNon]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hB x) 2) (sq_nonneg _)
  have hEq (j : J) (i : Fin 4) : ‖unitCutoffJetMultiplier (χ j) (hχ j) i 1 u‖ ^ 2 = ∫ x, F j i x := by
    rw [← complexL2_integral_norm_sq]
    apply integral_congr_ae
    filter_upwards [unitCutoffJetMultiplier_coe (χ j) (hχ j) i 1 u] with x hx
    rw [hx, norm_mul, mul_pow]
  simp only [screeningGradientError, hEq]
  simp_rw [← integral_finset_sum Finset.univ (fun i _ => hF _ i)]
  have hF' (j : J) : Integrable (fun x : UnitTorus => ∑ i : Fin 4, F j i x) :=
    integrable_finset_sum _ (fun i _ => hF j i)
  rw [← integral_finset_sum s (fun j _ => hF' j), ← complexL2_integral_norm_sq, ← integral_const_mul]
  refine integral_mono (integrable_finset_sum _ (fun j _ => hF' j)) (hu.const_mul E) fun x => ?_
  simp only [F, ← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (hPoint x) (sq_nonneg _)

theorem physicalScreenedOperator_IMS_error_le {J : Type*} (s : Finset J)
    (χ : J → C(UnitTorus, ℂ)) (hχ : ∀ j, ContDiff ℝ ∞ (fun x => χ j (torusProjection4 1 x)))
    (hReal : ∀ j x, conj (χ j x) = χ j x) (hPart : ∀ x : UnitTorus, ∑ j ∈ s, χ j x ^ 2 = 1)
    {m τ C E : ℝ} (hm : 0 < m) (hτ : 0 < τ) (hC : 0 ≤ C)
    (hDiff : ∀ x y : UnitTorus, (∑ j ∈ s, ‖χ j x - χ j y‖ ^ 2) ≤ C * dist x y ^ 2)
    (hPoint : ∀ x : UnitTorus, ∑ j ∈ s, ∑ i : Fin 4, ‖unitCutoffJet (χ j) i 1 x‖ ^ 2 ≤ E)
    (u : UnitTorusL2) : screeningGradientError s χ hχ u +
      (⟪u,screeningCorrectionDefect s χ (freeCorrection m τ hm hτ) u⟫_ℂ).re ≤
        (E + C * freeCorrectionKernel_secondMoment m τ / 2) * ‖u‖ ^ 2 := by
  rw [add_mul]
  exact add_le_add (screeningGradientError_le_of_pointwise s χ hχ hPoint u)
    ((Complex.re_le_norm _).trans (norm_screeningCorrectionDefect_inner_le_secondMoment s χ hReal hPart hm hτ hC hDiff u))

end FixedMass
