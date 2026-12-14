import Mathlib.MeasureTheory.Integral.Prod

/-! Conditional averaging when the retained input and the outside copy
are independent. -/

open Filter Function MeasureTheory Set

noncomputable section
namespace FixedMass

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
  {μ : Measure A} {ν : Measure B} [SFinite μ] [IsProbabilityMeasure ν]

/-- Average the observable over the independent outside input. -/
def regionalProductAverage (ν : Measure B) (F : A × B → ℝ) (x : A) : ℝ :=
  ∫ y, F (x,y) ∂ν

theorem measurable_regionalProductAverage (F : A × B → ℝ) (hF : Measurable F) :
    Measurable (regionalProductAverage ν F) :=
  hF.stronglyMeasurable.integral_prod_right'.measurable

/-- The regional average matches the original integral over every event
depending only on the retained input. -/
theorem setIntegral_regionalProductAverage (F : A × B → ℝ)
    (hF : Integrable F (μ.prod ν)) (S : Set A) :
    (∫ x in S, regionalProductAverage ν F x ∂μ) =
      ∫ p in Prod.fst ⁻¹' S, F p ∂μ.prod ν := by
  have hSet : Prod.fst ⁻¹' S = S ×ˢ (univ : Set B) := by
    ext p
    simp
  rw [hSet, ← Measure.restrict_prod_eq_prod_univ]
  change (∫ x, ∫ y, F (x,y) ∂ν ∂μ.restrict S) = _
  exact (integral_prod F (by rw [Measure.restrict_prod_eq_prod_univ]; exact hF.integrableOn)).symm

/-- The deterministic error for a local observable follows from comparing
two independent outside copies with the same retained input. -/
theorem ae_abs_sub_regionalProductAverage_le (F : A × B → ℝ)
    (hF : Measurable F) (hInt : Integrable F (μ.prod ν)) (d : ℝ)
    (hOsc : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, ∀ᵐ y' ∂ν, |F (x,y) - F (x,y')| ≤ d) :
    ∀ᵐ p ∂μ.prod ν, |F p - regionalProductAverage ν F p.1| ≤ d := by
  have hMeas : MeasurableSet {p : A × B | |F p - regionalProductAverage ν F p.1| ≤ d} := by
    simpa only [Real.norm_eq_abs] using measurableSet_le
      (hF.sub ((measurable_regionalProductAverage (ν := ν) F hF).comp measurable_fst)).norm
      (measurable_const (a := d))
  apply (Measure.ae_prod_iff_ae_ae hMeas).2
  filter_upwards [hInt.prod_right_ae,hOsc] with x hx hOscX
  filter_upwards [hOscX] with y hy
  have hEq : F (x,y) - regionalProductAverage ν F x =
      ∫ y', (F (x,y) - F (x,y')) ∂ν := by
    rw [integral_sub (integrable_const _) hx]
    simp [regionalProductAverage]
  rw [hEq]
  simpa only [Real.norm_eq_abs, measureReal_univ_eq_one, mul_one] using
    (norm_integral_le_of_norm_le_const (μ := ν) (C := d) (f := fun y' ↦ F (x,y) - F (x,y'))
      ((show ∀ᵐ y' ∂ν, |F (x,y) - F (x,y')| ≤ d from hy).mono fun _ hz ↦
        by simpa only [Real.norm_eq_abs] using hz))

omit [SFinite μ] in
theorem ae_abs_regionalProductAverage_le (F : A × B → ℝ) {d : ℝ}
    (hBound : ∀ᵐ p ∂μ.prod ν, |F p| ≤ d) :
    ∀ᵐ x ∂μ, |regionalProductAverage ν F x| ≤ d := by
  filter_upwards [Measure.ae_ae_of_ae_prod hBound] with x hx
  simpa only [regionalProductAverage,Real.norm_eq_abs,measureReal_univ_eq_one,mul_one] using
    (norm_integral_le_of_norm_le_const (μ := ν) (f := fun y ↦ F (x,y))
      (hx.mono fun _ hy ↦ by simpa only [Real.norm_eq_abs] using hy))

/-- On a probability space the centered conditional cell remains
centered and has at most twice the original absolute bound. -/
theorem centered_regionalProductAverage_bound [IsProbabilityMeasure μ]
    (F : A × B → ℝ) (hF : Measurable F) {d : ℝ} (hd : ∀ p, |F p| ≤ d) :
    let c := ∫ p, F p ∂μ.prod ν
    let G := fun x ↦ regionalProductAverage ν F x - c
    Measurable G ∧ (∫ x, G x ∂μ) = 0 ∧ ∀ x, |G x| ≤ 2 * d := by
  intro c G
  have hInt : Integrable F (μ.prod ν) :=
    (integrable_const d).mono' hF.aestronglyMeasurable
      (ae_of_all _ fun p ↦ by simpa only [Real.norm_eq_abs] using hd p)
  have hMeans : (∫ x, regionalProductAverage ν F x ∂μ) = c := by
    simpa only [Measure.restrict_univ, Set.preimage_univ] using
      setIntegral_regionalProductAverage F hInt (univ : Set A)
  refine ⟨(measurable_regionalProductAverage F hF).sub_const c, ?_, ?_⟩
  · change (∫ x, regionalProductAverage ν F x - c ∂μ) = 0
    have hAvgInt : Integrable (regionalProductAverage ν F) μ := hInt.integral_prod_left
    rw [integral_sub hAvgInt (integrable_const c), hMeans,
      integral_const, measureReal_univ_eq_one, one_smul, sub_self]
  · intro x
    have hAvg : |regionalProductAverage ν F x| ≤ d := by
      simpa only [regionalProductAverage, Real.norm_eq_abs, measureReal_univ_eq_one, mul_one] using
        norm_integral_le_of_norm_le_const (μ := ν) (C := d) (f := fun y ↦ F (x,y))
          (ae_of_all _ fun y ↦ by simpa only [Real.norm_eq_abs] using hd (x,y))
    have hC : |c| ≤ d := by
      simpa only [c, Real.norm_eq_abs, measureReal_univ_eq_one, mul_one] using
        norm_integral_le_of_norm_le_const (μ := μ.prod ν) (C := d) (f := F)
          (ae_of_all _ fun p ↦ by simpa only [Real.norm_eq_abs] using hd p)
    exact (abs_sub _ _).trans ((add_le_add hAvg hC).trans_eq (by ring))

end FixedMass
