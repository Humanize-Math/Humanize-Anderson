import FixedMass.PoissonContourAmplitudeBudget

/-! Bound the contour at each fixed residual field and centre array
before averaging them. Only real physical score and energy
observables need to be integrated over those outer variables. -/

open Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Interval NNReal

noncomputable section
namespace FixedMass

set_option maxHeartbeats 850000 in
theorem norm_conditional_contour_le_integrated_reference_envelope
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (Z Z₁ : ℂ) (R : ℝ → ℂ) (hR : IntervalIntegrable R volume 0 1)
    (hId : Z = Z₁ + Complex.I * ∫ y in Ioc (0 : ℝ) 1, R y)
    {Rare Clip : Set Ω} (hRare : MeasurableSet Rare) (hClip : MeasurableSet Clip)
    (F : ℝ → Ω → ℝ) (A C : Ω → ℝ)
    (hF : ∀ y, 0 < y → y ≤ 1 → Measurable (F y))
    (hA : Integrable A μ) (hC : Integrable C μ) (hCA : Integrable (fun p ↦ C p*A p) μ)
    {L J E : ℝ} (hL : 0 ≤ L) (hJ : 0 ≤ J)
    (hF₀ : ∀ y, 0 < y → y ≤ 1 → ∀ p, 0 ≤ F y p)
    (hF₁ : ∀ y, 0 < y → y ≤ 1 → ∀ p, F y p ≤ 2)
    (hA₀ : ∀ p, 0 ≤ A p) (hC₀ : ∀ p, 0 ≤ C p)
    (hGood : ∀ y, 0 < y → y ≤ 1 → ∀ᵐ p ∂μ, p ∉ Clip → F y p ≤ (J*y⁻¹)*A p)
    (hTop : ‖Z₁‖ ≤ ∫ p, Rare.indicator (F 1) p ∂μ)
    (hScore : ∀ y, 0 < y → y ≤ 1 →
      ‖R y‖ ≤ (∫ p, Rare.indicator (F y) p*C p ∂μ)+E) :
    ‖Z‖ ≤ J*(∫ p, Rare.indicator A p ∂μ)+2*μ.real Clip+
      Real.exp (-10*L)*(2*∫ p, Rare.indicator C p ∂μ) +
      10*L*J*(∫ p, Rare.indicator (fun p ↦ C p*A p) p ∂μ) +
      2*(∫ p, Clip.indicator (Rare.indicator C) p ∂μ)+E := by
  let a := Real.exp (-10*L)
  let B₀ := ∫ p, Rare.indicator A p ∂μ
  let G := Rare.indicator C
  let D := Rare.indicator (fun p ↦ C p*A p)
  let Cl := Clip.indicator G
  have hG : Integrable G μ := hC.indicator hRare
  have hD : Integrable D μ := hCA.indicator hRare
  have hCl : Integrable Cl μ := hG.indicator hClip
  have hCl₀ : 0 ≤ ∫ p, Cl p ∂μ :=
    integral_nonneg (fun p ↦ indicator_nonneg (fun w _ ↦ indicator_nonneg (fun v _ ↦ hC₀ v) w) p)
  have ha : a ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hTop' : ‖Z₁‖ ≤ J*B₀+2*μ.real Clip :=
    hTop.trans (integral_rare_contrast_le_reference_energy hRare hClip
      (hF 1 zero_lt_one le_rfl) hA (by norm_num) hJ (hF₀ 1 zero_lt_one le_rfl)
      (hF₁ 1 zero_lt_one le_rfl) hA₀ (by simpa only [inv_one,mul_one] using hGood 1 zero_lt_one le_rfl))
  have hI (y : ℝ) (hy : 0 < y) (hy₁ : y ≤ 1) :
      Integrable (fun p ↦ Rare.indicator (F y) p*C p) μ := by
    have hAM : AEStronglyMeasurable (fun p ↦ Rare.indicator (F y) p*C p) μ :=
      ((hF y hy hy₁).indicator hRare).aestronglyMeasurable.mul hC.aestronglyMeasurable
    refine (hG.const_mul 2).mono' hAM (ae_of_all _ fun p ↦ ?_)
    by_cases h : p ∈ Rare
    · rw [indicator_of_mem h,Real.norm_of_nonneg (mul_nonneg (hF₀ y hy hy₁ p) (hC₀ p))]
      change F y p*C p ≤ 2*G p
      rw [show G p = C p from indicator_of_mem h _]
      exact mul_le_mul_of_nonneg_right (hF₁ y hy hy₁ p) (hC₀ p)
    · rw [indicator_of_not_mem h,zero_mul,norm_zero]
      change 0 ≤ 2*G p
      rw [show G p = 0 from indicator_of_not_mem h _,mul_zero]
  have hNear (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) a) :
      ‖R y‖ ≤ (2*∫ p, G p ∂μ)+(2*(∫ p, Cl p ∂μ)+E) := by
    have hy₁ := hy.2.le.trans ha
    have hM : (∫ p, Rare.indicator (F y) p*C p ∂μ) ≤ 2*∫ p, G p ∂μ := by
      rw [← integral_const_mul]
      refine integral_mono (hI y hy.1 hy₁) (hG.const_mul 2) fun p ↦ ?_
      by_cases h : p ∈ Rare
      · rw [indicator_of_mem h,show G p = C p from indicator_of_mem h _]
        exact mul_le_mul_of_nonneg_right (hF₁ y hy.1 hy₁ p) (hC₀ p)
      · rw [indicator_of_not_mem h,show G p = 0 from indicator_of_not_mem h _,zero_mul,mul_zero]
    exact (hScore y hy.1 hy₁).trans ((add_le_add_right hM E).trans (by linarith only [hCl₀]))
  have hFar (y : ℝ) (hy : y ∈ Ioo a (1 : ℝ)) :
      ‖R y‖ ≤ (J*∫ p, D p ∂μ)*y⁻¹+(2*(∫ p, Cl p ∂μ)+E) := by
    have hy₀ : 0 < y := (Real.exp_pos _).trans hy.1
    have hM : (∫ p, Rare.indicator (F y) p*C p ∂μ) ≤
        (J*y⁻¹)*(∫ p, D p ∂μ)+2*(∫ p, Cl p ∂μ) := by
      have h := integral_mono_ae (hI y hy₀ hy.2.le) ((hD.const_mul (J*y⁻¹)).add (hCl.const_mul 2)) (by
        filter_upwards [hGood y hy₀ hy.2.le] with p hp
        change Rare.indicator (F y) p*C p ≤ (J*y⁻¹)*D p+2*Cl p
        by_cases hr : p ∈ Rare
        · rw [indicator_of_mem hr,show D p = C p*A p from indicator_of_mem hr _]
          by_cases hc : p ∈ Clip
          · rw [show Cl p = C p from (indicator_of_mem hc _).trans (indicator_of_mem hr _)]
            exact (mul_le_mul_of_nonneg_right (hF₁ y hy₀ hy.2.le p) (hC₀ p)).trans
              (le_add_of_nonneg_left (mul_nonneg (mul_nonneg hJ (inv_nonneg.mpr hy₀.le))
                (mul_nonneg (hC₀ p) (hA₀ p))))
          · rw [show Cl p = 0 from indicator_of_not_mem hc _,mul_zero,add_zero]
            exact (mul_le_mul_of_nonneg_right (hp hc) (hC₀ p)).trans_eq (by ring)
        · rw [indicator_of_not_mem hr,zero_mul,show D p = 0 from indicator_of_not_mem hr _,mul_zero,zero_add]
          exact mul_nonneg (by norm_num) (indicator_nonneg (fun _ _ ↦ indicator_nonneg (fun _ _ ↦ hC₀ _) _) p))
      change (∫ p, Rare.indicator (F y) p*C p ∂μ) ≤ ∫ p, (J*y⁻¹)*D p+2*Cl p ∂μ at h
      rw [integral_add (hD.const_mul _) (hCl.const_mul 2),integral_const_mul,integral_const_mul] at h
      exact h
    exact (hScore y hy₀ hy.2.le).trans ((add_le_add_right hM E).trans_eq (by ring))
  have h := norm_gaussian_contour_exponential_cutoff_le Z Z₁ R hL hId hR hNear hFar
  exact h.trans ((add_le_add_right hTop' _).trans_eq (by dsimp only [B₀,G,D,Cl]; ring))

end FixedMass
