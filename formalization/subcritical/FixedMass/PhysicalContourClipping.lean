import FixedMass.PhysicalFrozenCandidateGaussianPhase
import FixedMass.PhysicalTerminalClipping

/-! The real boundary replacement for the local contour is controlled
by the true clipping event on either marginal. -/

open Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal FixedMass InnerProductSpace NNReal

noncomputable section
namespace FixedMass

theorem norm_integral_weighted_comparison_sub_le_four_prob
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {C : Set Ω} (hC : MeasurableSet C)
    (A₁ A₀ B₁ B₀ : Ω → ℂ) (w : Ω → ℝ)
    (hA₁ : ∀ p, ‖A₁ p‖ ≤ 1) (hA₀ : ∀ p, ‖A₀ p‖ ≤ 1)
    (hB₁ : ∀ p, ‖B₁ p‖ ≤ 1) (hB₀ : ∀ p, ‖B₀ p‖ ≤ 1)
    (hw : ∀ p, 0 ≤ w p ∧ w p ≤ 1)
    (hIntA : Integrable (fun p ↦ (w p : ℂ)*(A₁ p-A₀ p)) μ)
    (hIntB : Integrable (fun p ↦ (w p : ℂ)*(B₁ p-B₀ p)) μ)
    (hMatch : ∀ᵐ p ∂μ, p ∉ C → A₁ p = B₁ p ∧ A₀ p = B₀ p) :
    ‖(∫ p, (w p : ℂ)*(A₁ p-A₀ p) ∂μ) - (∫ p, (w p : ℂ)*(B₁ p-B₀ p) ∂μ)‖ ≤
      4*μ.real C := by
  have hCt : Integrable (C.indicator (fun _ : Ω ↦ (4 : ℝ))) μ := (integrable_const _).indicator hC
  rw [← integral_sub hIntA hIntB]
  calc
    _ ≤ ∫ p, C.indicator (fun _ : Ω ↦ (4 : ℝ)) p ∂μ := by
      apply norm_integral_le_of_norm_le hCt
      filter_upwards [hMatch] with p hp
      by_cases h : p ∈ C
      · rw [indicator_of_mem h,← mul_sub,norm_mul,Complex.norm_real,Real.norm_of_nonneg (hw p).1]
        have hSub : ‖A₁ p-A₀ p-(B₁ p-B₀ p)‖ ≤ 4 := by
          have hA := (norm_sub_le (A₁ p) (A₀ p)).trans (add_le_add (hA₁ p) (hA₀ p))
          have hB := (norm_sub_le (B₁ p) (B₀ p)).trans (add_le_add (hB₁ p) (hB₀ p))
          exact (norm_sub_le _ _).trans ((add_le_add hA hB).trans_eq (by norm_num))
        exact (mul_le_mul_of_nonneg_left hSub (hw p).1).trans
          (mul_le_of_le_one_left (by norm_num) (hw p).2)
      · rw [indicator_of_not_mem h,(hp h).1,(hp h).2,sub_self,norm_zero]
    _ = _ := by
      rw [integral_indicator hC,integral_const,Measure.real_def]
      simp [mul_comm]
      rfl

/-- In the same comparison, errors from the two individual clipping
events add even when the marginal clipping events are dependent. -/
theorem norm_integral_weighted_comparison_sub_le_four_marginal_probs
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {C₀ C₁ : Set Ω} (hC₀ : MeasurableSet C₀) (hC₁ : MeasurableSet C₁)
    (A₁ A₀ B₁ B₀ : Ω → ℂ) (w : Ω → ℝ)
    (hA₁ : ∀ p, ‖A₁ p‖ ≤ 1) (hA₀ : ∀ p, ‖A₀ p‖ ≤ 1)
    (hB₁ : ∀ p, ‖B₁ p‖ ≤ 1) (hB₀ : ∀ p, ‖B₀ p‖ ≤ 1)
    (hw : ∀ p, 0 ≤ w p ∧ w p ≤ 1)
    (hIntA : Integrable (fun p ↦ (w p : ℂ)*(A₁ p-A₀ p)) μ)
    (hIntB : Integrable (fun p ↦ (w p : ℂ)*(B₁ p-B₀ p)) μ)
    (hMatch₀ : ∀ᵐ p ∂μ, p ∉ C₀ → A₀ p = B₀ p)
    (hMatch₁ : ∀ᵐ p ∂μ, p ∉ C₁ → A₁ p = B₁ p) :
    ‖(∫ p, (w p : ℂ)*(A₁ p-A₀ p) ∂μ) - (∫ p, (w p : ℂ)*(B₁ p-B₀ p) ∂μ)‖ ≤
      4*(μ.real C₀+μ.real C₁) := by
  refine (norm_integral_weighted_comparison_sub_le_four_prob (hC₀.union hC₁) A₁ A₀ B₁ B₀ w
    hA₁ hA₀ hB₁ hB₀ hw hIntA hIntB ?_).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  · filter_upwards [hMatch₀,hMatch₁] with p h₀ h₁ hp
    exact ⟨h₁ (fun h ↦ hp (Or.inr h)),h₀ (fun h ↦ hp (Or.inl h))⟩
  · exact measureReal_union_le C₀ C₁

end FixedMass
