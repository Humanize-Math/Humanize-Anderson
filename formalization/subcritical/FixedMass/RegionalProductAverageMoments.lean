import FixedMass.RegionalProductAverage
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul

/-! Conditional independent-copy averaging preserves the full
nonlinear single-cell moment bounds by Jensen's inequality. -/

open Filter Function MeasureTheory Set
open scoped BigOperators ENNReal

noncomputable section
namespace FixedMass

theorem abs_integral_pow_le_integral_abs_pow {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Integrable X μ) {n : ℕ}
    (hPow : Integrable (fun p ↦ |X p|^n) μ) :
    |∫ p, X p ∂μ|^n ≤ ∫ p, |X p|^n ∂μ := by
  have hAbs : Integrable (fun p ↦ |X p|) μ := by simpa only [Real.norm_eq_abs] using hX.norm
  have hAbsLe : |∫ p, X p ∂μ| ≤ ∫ p, |X p| ∂μ := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm X (μ := μ)
  have hJ := (convexOn_pow (𝕜 := ℝ) n).map_integral_le
    (continuous_id.pow n).continuousOn isClosed_Ici (f := fun p ↦ |X p|)
    (ae_of_all _ fun p ↦ mem_Ici.mpr (abs_nonneg (X p))) hAbs hPow
  exact (pow_le_pow_left₀ (abs_nonneg _) hAbsLe n).trans hJ

set_option maxHeartbeats 850000 in
theorem integral_abs_regionalProductAverage_pow_le
    {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] {μ : Measure A} {ν : Measure B}
    [SFinite μ] [IsProbabilityMeasure ν] (F : A × B → ℝ) (hF : Measurable F)
    (hI : Integrable F (μ.prod ν)) {n : ℕ} (hPow : Integrable (fun p ↦ |F p|^n) (μ.prod ν)) :
    Integrable (fun x ↦ |regionalProductAverage ν F x|^n) μ ∧
      (∫ x, |regionalProductAverage ν F x|^n ∂μ) ≤ ∫ p, |F p|^n ∂μ.prod ν := by
  let G (x : A) := ∫ y, |F (x,y)|^n ∂ν
  have hGI : Integrable G μ := hPow.integral_prod_left
  have hD : ∀ᵐ x ∂μ, |regionalProductAverage ν F x|^n ≤ G x := by
    filter_upwards [hI.prod_right_ae,hPow.prod_right_ae] with x hx hxn
    exact abs_integral_pow_le_integral_abs_pow hx hxn
  have hA : Measurable (fun x ↦ |regionalProductAverage ν F x|^n) := by
    simpa only [Real.norm_eq_abs] using (measurable_regionalProductAverage (ν := ν) F hF).norm.pow_const n
  have hAI : Integrable (fun x ↦ |regionalProductAverage ν F x|^n) μ :=
    hGI.mono' hA.aestronglyMeasurable (hD.mono fun x hx ↦ by
      rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _)]
      exact hx)
  exact ⟨hAI,(integral_mono_ae hAI hGI hD).trans_eq (integral_prod (fun p ↦ |F p|^n) hPow).symm⟩

end FixedMass
