import FixedMass.NonlinearUnboundedSpatialMoments

/-! A common moment bound for the product of two local rough envelopes. -/

open Filter Function MeasureTheory

noncomputable section
namespace FixedMass

theorem integral_abs_pow_le_of_local_envelope_product
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {F X Y : Ω → ℝ} (hF : Measurable F) {B A : ℝ} (hB : 0 ≤ B)
    (hDom : ∀ᵐ ω ∂P, |F ω| ≤ B*(X ω*Y ω))
    (n : ℕ) (hXI : Integrable (fun ω ↦ (X ω)^(2*n)) P)
    (hYI : Integrable (fun ω ↦ (Y ω)^(2*n)) P)
    (hXM : (∫ ω, (X ω)^(2*n) ∂P) ≤ A^(2*n))
    (hYM : (∫ ω, (Y ω)^(2*n) ∂P) ≤ A^(2*n)) :
    Integrable (fun ω ↦ |F ω|^n) P ∧ (∫ ω, |F ω|^n ∂P) ≤ (B*A^2)^n := by
  have hPoint : ∀ᵐ ω ∂P, |F ω|^n ≤ B^n*(((X ω)^(2*n)+(Y ω)^(2*n))/2) := by
    filter_upwards [hDom] with ω hω
    have hAM : (X ω*Y ω)^n ≤ ((X ω)^(2*n)+(Y ω)^(2*n))/2 := by
      rw [mul_pow,show 2*n = n*2 by omega,pow_mul,pow_mul]
      nlinarith only [sq_nonneg ((X ω)^n-(Y ω)^n)]
    refine (pow_le_pow_left₀ (abs_nonneg _) hω n).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left hAM (pow_nonneg hB _)
  have hR : Integrable (fun ω ↦ B^n*(((X ω)^(2*n)+(Y ω)^(2*n))/2)) P :=
    ((hXI.add hYI).div_const 2).const_mul _
  have hFI : Integrable (fun ω ↦ |F ω|^n) P := by
    have hm : Measurable (fun ω ↦ |F ω|^n) := by
      simpa only [Real.norm_eq_abs] using hF.norm.pow_const n
    exact hR.mono' hm.aestronglyMeasurable (hPoint.mono fun ω hω ↦ by
      rwa [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _)])
  refine ⟨hFI,(integral_mono_ae hFI hR hPoint).trans ?_⟩
  rw [integral_const_mul,integral_div,integral_add hXI hYI]
  have hAA : ((A^(2*n)+A^(2*n))/2) = (A^2)^n := by rw [pow_mul]; ring
  exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (add_le_add hXM hYM) (by norm_num))
    (pow_nonneg hB _)).trans_eq (by rw [hAA,mul_pow])

end FixedMass
