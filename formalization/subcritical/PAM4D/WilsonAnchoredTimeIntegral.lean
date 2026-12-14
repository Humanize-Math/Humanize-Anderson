import PAM4D.EndpointAnchoredNorm

/-!
# Time integration in the complete anchored Haar norm
-/

open Function MeasureTheory
open scoped Classical ENNReal

noncomputable section
namespace PAM4D

variable {L : ℝ} [Fact (0 < L)] {I : Type*} [Fintype I]
local notation "T" => PAMTorus L

theorem endpointAnchoredNorm_add_le (r : ℝ) (P : ℕ) {F G : (I → T) → ℂ}
    (hF : Measurable F) :
    endpointAnchoredNorm r P (fun z ↦ F z + G z) ≤ endpointAnchoredNorm r P F + endpointAnchoredNorm r P G := by
  apply iSup_le
  intro i
  apply iSup_le
  intro x
  let e (z : OtherEndpoint i → T) := fillEndpoint i x z
  have he : Measurable e := (measurable_fillEndpoint i).comp (measurable_const.prodMk measurable_id)
  let w (z : OtherEndpoint i → T) := endpointWeight r P (e z)
  have hW : Measurable w := (endpointWeight_measurable r P i).comp he
  let f (z : OtherEndpoint i → T) := w z * ‖F (e z)‖ₑ
  let g (z : OtherEndpoint i → T) := w z * ‖G (e z)‖ₑ
  have hf : Measurable f := hW.mul (hF.comp he).enorm
  have hDom (z : OtherEndpoint i → T) : w z * ‖F (e z) + G (e z)‖ₑ ≤ f z + g z :=
    (mul_le_mul_left' (enorm_add_le _ _) _).trans_eq (mul_add _ _ _)
  change (∫⁻ z, w z * ‖F (e z) + G (e z)‖ₑ) ≤ _
  refine (lintegral_mono hDom).trans ?_
  rw [lintegral_add_left hf g]
  exact add_le_add (endpointAnchoredSlice_le r P F i x) (endpointAnchoredSlice_le r P G i x)

theorem endpointAnchoredNorm_integral_le (r : ℝ) (P : ℕ) {S : Type*} [MeasurableSpace S]
    (ν : Measure S) [SFinite ν] (F : S → (I → T) → ℂ) (hF : Measurable (uncurry F)) :
    endpointAnchoredNorm r P (fun z ↦ ∫ s, F s z ∂ν) ≤ ∫⁻ s, endpointAnchoredNorm r P (F s) ∂ν := by
  apply iSup_le
  intro i
  apply iSup_le
  intro x
  let e (z : OtherEndpoint i → T) := fillEndpoint i x z
  have he : Measurable e := (measurable_fillEndpoint i).comp (measurable_const.prodMk measurable_id)
  let w (z : OtherEndpoint i → T) := endpointWeight r P (e z)
  have hW : Measurable w := (endpointWeight_measurable r P i).comp he
  let f (z : (OtherEndpoint i → T) × S) := w z.1 * ‖F z.2 (e z.1)‖ₑ
  have hf : Measurable f := (hW.comp measurable_fst).mul
    (hF.comp (measurable_snd.prodMk (he.comp measurable_fst))).enorm
  have hDom (z : OtherEndpoint i → T) : w z * ‖∫ s, F s (e z) ∂ν‖ₑ ≤ ∫⁻ s, f (z, s) ∂ν := by
    have hFs : Measurable (fun s : S ↦ F s (e z)) := hF.comp (measurable_id.prodMk measurable_const)
    rw [show (fun s ↦ f (z, s)) = (fun s ↦ w z * ‖F s (e z)‖ₑ) from rfl, lintegral_const_mul _ hFs.enorm]
    exact mul_le_mul_left' (enorm_integral_le_lintegral_enorm _) _
  change (∫⁻ z, w z * ‖∫ s, F s (e z) ∂ν‖ₑ) ≤ _
  refine (lintegral_mono hDom).trans ?_
  rw [lintegral_lintegral_swap hf.aemeasurable]
  exact lintegral_mono fun s ↦ endpointAnchoredSlice_le r P (F s) i x

/-- Convert the target-radius Duhamel equality to an integral inequality
and insert the normalized propagator bounds. The endpointwise Bochner
integral is the one in the Duhamel equality. -/
theorem endpointAnchoredNorm_duhamel_le {S : Type*} [MeasurableSpace S] (ν : Measure S) [SFinite ν]
    (r : ℝ) (P k : ℕ) (F₀ F₁ : (I → T) → ℂ) (Y : S → (I → T) → ℂ)
    (hF₀ : Measurable F₀) (hY : Measurable (uncurry Y))
    (hD : ∀ z, F₁ z = F₀ z + ∫ s, Y s z ∂ν) (D : ℝ≥0∞) (b : S → ℝ≥0∞)
    (hD₀ : aritySpatialScale r k * endpointAnchoredNorm r P F₀ ≤ D)
    (hBound : ∀ᵐ s ∂ν, aritySpatialScale r k * endpointAnchoredNorm r P (Y s) ≤ b s) :
    aritySpatialScale r k * endpointAnchoredNorm r P F₁ ≤ D + ∫⁻ s, b s ∂ν := by
  rw [funext hD]
  refine (mul_le_mul_left' (endpointAnchoredNorm_add_le r P hF₀) _).trans ?_
  rw [mul_add]
  refine add_le_add hD₀ ((mul_le_mul_left' (endpointAnchoredNorm_integral_le r P ν Y hY) _).trans ?_)
  have hFinite : aritySpatialScale r k ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [← lintegral_const_mul' (aritySpatialScale r k) _ hFinite]
  exact lintegral_mono_ae hBound

end PAM4D
