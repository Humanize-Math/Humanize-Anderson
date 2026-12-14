import FixedMass.RareHeatSchur

/-! A real nonnegative Schur majorant controls the squared norm of
a complex kernel applied to a real input. -/

open Function MeasureTheory Filter
open scoped ENNReal InnerProductSpace

noncomputable section
namespace FixedMass

set_option maxHeartbeats 2300000 in
theorem integral_sq_apply_complex_kernel_le_of_schur
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
    {K : X × Y → ℂ} (hK : Measurable K)
    {k : X × Y → ℝ} (hk : Measurable k) (hDom : ∀ z, ‖K z‖ ≤ k z)
    {D C : ℝ} (hD : ∀ z, k z ≤ D) (hC : 0 < C)
    (hRowInt : ∀ x, Integrable (fun y => k (x,y)) ν)
    (hColInt : ∀ᵐ y ∂ν, Integrable (fun x => k (x,y)) μ)
    (hRow : ∀ x, (∫ y, k (x,y) ∂ν) ≤ C)
    (hCol : ∀ᵐ y ∂ν, (∫ x, k (x,y) ∂μ) ≤ C)
    {u : Y → ℝ} (hu : Measurable u) (hu₂ : Integrable (fun y => u y ^ 2) ν) :
    let g (x : X) := ∫ y, K (x,y) * (u y:ℂ) ∂ν
    (∀ x, Integrable (fun y => K (x,y) * (u y:ℂ)) ν) ∧
      Integrable (fun x => ‖g x‖ ^ 2) μ ∧
      (∫ x, ‖g x‖ ^ 2 ∂μ) ≤ C^2 * ∫ y, u y ^ 2 ∂ν := by
  intro g
  let k₀ (z : X × Y) := C⁻¹*k z
  have hk₀ : Measurable k₀ := hk.const_mul _
  have hPos (z : X × Y) : 0 ≤ k₀ z :=
    mul_nonneg (inv_nonneg.mpr hC.le) ((norm_nonneg _).trans (hDom z))
  have hD₀ (z : X × Y) : k₀ z ≤ C⁻¹*D := mul_le_mul_of_nonneg_left (hD z) (inv_nonneg.mpr hC.le)
  have hRow₀ (x : X) : (∫ y,k₀ (x,y) ∂ν) ≤ 1 := by
    change (∫ y,C⁻¹*k (x,y) ∂ν) ≤ 1
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (hRow x) (inv_nonneg.mpr hC.le)).trans_eq (inv_mul_cancel₀ hC.ne')
  have hCol₀ : ∀ᵐ y ∂ν, (∫ x,k₀ (x,y) ∂μ) ≤ 1 := by
    filter_upwards [hCol] with y hy
    change (∫ x,C⁻¹*k (x,y) ∂μ) ≤ 1
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hy (inv_nonneg.mpr hC.le)).trans_eq (inv_mul_cancel₀ hC.ne')
  have hNorm₂ : Integrable (fun y => (‖u y‖)^2) ν := by simpa only [Real.norm_eq_abs,sq_abs] using hu₂
  obtain ⟨hI,hG,hG₂⟩ := integral_sq_apply_kernel_le hk₀ hPos hD₀ zero_le_one
    (fun x ↦ (hRowInt x).const_mul _) (hColInt.mono fun _ hy ↦ hy.const_mul _) hRow₀ hCol₀ hu.norm hNorm₂
  let G (x : X) := ∫ y,k₀ (x,y)*‖u y‖ ∂ν
  have hKI (x : X) : Integrable (fun y => K (x,y)*(u y:ℂ)) ν := by
    have hMeas : Measurable (fun y : Y ↦ K (x,y)*(u y:ℂ)) :=
      (hK.comp (measurable_const.prodMk measurable_id)).mul (Complex.continuous_ofReal.measurable.comp hu)
    refine ((hI x).const_mul C).mono' hMeas.aestronglyMeasurable (.of_forall fun y ↦ ?_)
    rw [norm_mul,Complex.norm_real]
    have he : C*(k₀ (x,y)*‖u y‖) = k (x,y)*‖u y‖ := by
      dsimp only [k₀]
      rw [← mul_assoc,← mul_assoc,mul_inv_cancel₀ hC.ne',one_mul]
    rw [he]
    exact mul_le_mul_of_nonneg_right (hDom _) (norm_nonneg _)
  have hNorm (x : X) : ‖g x‖ ≤ C*G x := by
    have hh := integral_mono (hKI x).norm ((hI x).const_mul C) fun y ↦ by
      rw [norm_mul,Complex.norm_real]
      have he : C*(k₀ (x,y)*‖u y‖) = k (x,y)*‖u y‖ := by
        dsimp only [k₀]
        rw [← mul_assoc,← mul_assoc,mul_inv_cancel₀ hC.ne',one_mul]
      rw [he]
      exact mul_le_mul_of_nonneg_right (hDom _) (norm_nonneg _)
    exact (norm_integral_le_integral_norm _).trans (hh.trans_eq (integral_const_mul _ _))
  have hgM : StronglyMeasurable g :=
    (hK.mul ((Complex.continuous_ofReal.measurable.comp hu).comp measurable_snd)).stronglyMeasurable.integral_prod_right'
  have hgI : Integrable (fun x => ‖g x‖^2) μ := by
    refine (hG.const_mul (C^2)).mono' (hgM.norm.measurable.pow_const 2).aestronglyMeasurable
      (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _),← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hNorm x) 2
  refine ⟨hKI,hgI,?_⟩
  have hh := integral_mono hgI (hG.const_mul (C^2)) fun x ↦ by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hNorm x) 2
  rw [integral_const_mul] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (by simpa only [one_mul,Real.norm_eq_abs,sq_abs] using hG₂)
    (sq_nonneg C))

end FixedMass
