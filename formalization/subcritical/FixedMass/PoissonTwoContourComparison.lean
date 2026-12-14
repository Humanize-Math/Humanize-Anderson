import FixedMass.PhysicalContourClipping

/-! Two comparisons to the same analytic reference cancel it on the real
line. The direct add-one phase is recovered up to the true clipping error. -/

open Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace FixedMass
noncomputable section

theorem norm_actual_addOne_integral_le_two_contrasts
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Clip : Set Ω} (hClip : MeasurableSet Clip)
    (F X Y₀ Y₁ : Ω → ℂ) (w : Ω → ℝ)
    (hF : Measurable F) (hX : Measurable X) (hY₀ : Measurable Y₀) (hY₁ : Measurable Y₁)
    (hw : Measurable w) (hFB : ∀ p, ‖F p‖ ≤ 2) (hXB : ∀ p, ‖X p‖ ≤ 1)
    (hY₀B : ∀ p, ‖Y₀ p‖ ≤ 1) (hY₁B : ∀ p, ‖Y₁ p‖ ≤ 1)
    (hwB : ∀ p, 0 ≤ w p ∧ w p ≤ 1)
    (hAgree : ∀ᵐ p ∂μ, p ∉ Clip → F p = (w p : ℂ)*(Y₁ p-Y₀ p))
    (E₀ E₁ : ℝ)
    (hE₀ : ‖∫ p, (w p : ℂ)*(Y₀ p-X p) ∂μ‖ ≤ E₀)
    (hE₁ : ‖∫ p, (w p : ℂ)*(Y₁ p-X p) ∂μ‖ ≤ E₁) :
    ‖∫ p, F p ∂μ‖ ≤ E₀+E₁+4*μ.real Clip := by
  let A (p : Ω) := (w p : ℂ)*(Y₁ p-X p)
  let B (p : Ω) := (w p : ℂ)*(Y₀ p-X p)
  let D (p : Ω) := (w p : ℂ)*(Y₁ p-Y₀ p)
  have hD (p : Ω) : D p = A p-B p := by dsimp only [D,A,B]; ring
  have hWeighted (Y Z : Ω → ℂ) (hY : ∀ p, ‖Y p‖ ≤ 1) (hZ : ∀ p, ‖Z p‖ ≤ 1) (p : Ω) :
      ‖(w p : ℂ)*(Y p-Z p)‖ ≤ 2 := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (hwB p).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hwB p).2).trans
      ((norm_sub_le _ _).trans ((add_le_add (hY p) (hZ p)).trans_eq (by norm_num)))
  have hWI (Y Z : Ω → ℂ) (hY : Measurable Y) (hZ : Measurable Z)
      (hYB : ∀ p, ‖Y p‖ ≤ 1) (hZB : ∀ p, ‖Z p‖ ≤ 1) :
      Integrable (fun p ↦ (w p : ℂ)*(Y p-Z p)) μ :=
    (integrable_const (2 : ℝ)).mono'
      ((Complex.continuous_ofReal.measurable.comp hw).mul (hY.sub hZ)).aestronglyMeasurable
      (ae_of_all _ (hWeighted Y Z hYB hZB))
  have hAI : Integrable A μ := hWI Y₁ X hY₁ hX hY₁B hXB
  have hBI : Integrable B μ := hWI Y₀ X hY₀ hX hY₀B hXB
  have hDI : Integrable D μ := hWI Y₁ Y₀ hY₁ hY₀ hY₁B hY₀B
  have hFI : Integrable F μ := (integrable_const (2 : ℝ)).mono' hF.aestronglyMeasurable (ae_of_all _ hFB)
  have hErr : ‖(∫ p, F p ∂μ)-(∫ p, D p ∂μ)‖ ≤ 4*μ.real Clip := by
    have hMass : (∫ p, Clip.indicator (fun _ : Ω ↦ (4 : ℝ)) p ∂μ) = 4*μ.real Clip := by
      rw [integral_indicator_const _ hClip,smul_eq_mul,mul_comm]
    rw [← integral_sub hFI hDI, ← hMass]
    apply norm_integral_le_of_norm_le ((integrable_const (4 : ℝ)).indicator hClip)
    filter_upwards [hAgree] with p hp
    by_cases h : p ∈ Clip
    · rw [indicator_of_mem h]
      exact (norm_sub_le _ _).trans
        ((add_le_add (hFB p) (hWeighted Y₁ Y₀ hY₁B hY₀B p)).trans_eq (by norm_num))
    · rw [indicator_of_not_mem h,show F p = D p from hp h,sub_self,norm_zero]
  have hRef : ‖∫ p, D p ∂μ‖ ≤ E₀+E₁ := by
    rw [funext hD, integral_sub hAI hBI]
    exact (norm_sub_le _ _).trans ((add_le_add hE₁ hE₀).trans_eq (add_comm _ _))
  have h := norm_add_le ((∫ p, F p ∂μ)-(∫ p, D p ∂μ)) (∫ p, D p ∂μ)
  rw [sub_add_cancel] at h
  exact h.trans ((add_le_add hErr hRef).trans_eq (add_comm _ _))

end
end FixedMass
