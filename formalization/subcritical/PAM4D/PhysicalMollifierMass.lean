import PAM4D.NoisePhysicalScaling

/-! Signed mass preservation by physical dilation and Haar periodization. -/

open Function MeasureTheory Set
open scoped BigOperators Classical

noncomputable section
namespace PAM4D

theorem integral_mollifierPeriodize {n : ℕ} {L R : ℝ} (hL : 1 ≤ L) (hR : 0 ≤ R)
    (f : Coordinates n → ℂ) (hf : Integrable f) (hSupport : ∀ x, R < ‖x‖ → f x = 0) :
    (∫ x in periodCell L, mollifierPeriodize L f x) = ∫ x, f x := by
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  let S := mollifierStencil n R
  have hS (x : Coordinates n) (hx : x ∈ periodCell L) :
      mollifierPeriodize L f x = ∑ k ∈ S, f (x + gridPoint L k) :=
    mollifierPeriodize_eq_stencil hL hR f hSupport hx
  rw [setIntegral_congr_fun (periodCell_measurable hL₀) hS]
  exact integral_grid_translates hL₀ f hf S (fun k hk x hx =>
    hSupport _ (lt_of_not_ge fun h => hk (support_translate_mem_stencil hL hR hx h)))

/-- Compactly supported real mollifiers preserve their signed integral
exactly on the periodized physical torus. -/
theorem torusRealMollifier_integral {L R : ℝ} [Fact (0 < L)] (hL : 1 ≤ L) (hR : 0 ≤ R)
    (φ : Coordinates 4 → ℝ) (hφ : Measurable φ) (hI : Integrable φ)
    (hSupport : ∀ x, R < ‖x‖ → φ x = 0) : (∫ x, torusRealMollifier L φ x) = ∫ x, φ x := by
  have hComplex (x : Coordinates 4) (hx : R < ‖x‖) : (φ x : ℂ) = 0 := by simp only [hSupport x hx, Complex.ofReal_zero]
  have hI₀ : Integrable (fun x => (φ x : ℂ)) := hI.ofReal
  apply Complex.ofReal_injective
  simp_rw [← integral_complex_ofReal, torusRealMollifier_cast]
  let f : Coordinates 4 → ℂ := fun x => φ x
  have hm : Measurable (torusPeriodizedMollifier L f) :=
    torusPeriodizedMollifier_measurable hL hR (Complex.continuous_ofReal.measurable.comp hφ) hComplex
  change (∫ x, torusPeriodizedMollifier L f x) = ∫ x, f x
  rw [← (torusProjection4_measurePreserving L).map_eq,
    integral_map (torusProjection4_measurePreserving L).measurable.aemeasurable hm.aestronglyMeasurable]
  simp only [torusPeriodizedMollifier_projection]
  exact integral_mollifierPeriodize hL hR _ hI₀ hComplex

theorem realMollifierDilation4_integral {ε : ℝ} (hε : 0 < ε) (φ : Coordinates 4 → ℝ) :
    (∫ x, realMollifierDilation4 ε φ x) = ∫ x, φ x := by
  have hdim : Module.finrank ℝ (Coordinates 4) = 4 := by simp [Coordinates, Module.finrank_pi]
  simp only [realMollifierDilation4, integral_const_mul]
  rw [Measure.integral_comp_inv_smul_of_nonneg volume φ hε.le, hdim, smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero _ hε.ne'), one_mul]

end PAM4D
