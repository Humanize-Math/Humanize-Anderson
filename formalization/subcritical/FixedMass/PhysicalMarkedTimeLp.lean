import FixedMass.RoughIntegralMoments
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Integrating a weighted pointwise Lp estimate in logarithmic scale
keeps the integrable spatial scale factor. -/

open Filter Function MeasureTheory Set
open scoped ENNReal

noncomputable section
namespace FixedMass

set_option maxHeartbeats 1300000 in
theorem eLpNorm_integral_le_integral_weight {Ω T : Type*}
    [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) (μ : Measure T) [IsProbabilityMeasure P]
    (F : Ω → T → ℝ) (hF : Measurable (uncurry F))
    (w : T → ℝ) (hw : Measurable w) (hw₀ : ∀ t, 0 < w t) (hWI : Integrable w μ)
    {D B : ℝ} (hB : 0 ≤ B)
    (hBound : ∀ᵐ ω ∂P, ∀ t, ‖F ω t‖ ≤ D*w t)
    {p : ℕ} (hp : 0 < p)
    (hMom : ∀ t, eLpNorm (fun ω => F ω t) p P ≤ ENNReal.ofReal (B*w t)) :
    eLpNorm (fun ω => ∫ t,F ω t ∂μ) p P ≤ ENNReal.ofReal ((∫ t,w t ∂μ)*B) := by
  let ν := μ.withDensity (fun t => ENNReal.ofReal (w t))
  have hν : ν univ = ENNReal.ofReal (∫ t,w t ∂μ) := by
    rw [show ν = μ.withDensity (fun t => ENNReal.ofReal (w t)) from rfl,withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ,← ofReal_integral_eq_lintegral_ofReal hWI (.of_forall fun t => (hw₀ t).le)]
  letI : IsFiniteMeasure ν := ⟨by rw [hν]; exact ENNReal.ofReal_lt_top⟩
  let G (ω : Ω) (t : T) := F ω t/w t
  have hGm : Measurable (uncurry G) := hF.div (hw.comp measurable_snd)
  have hGBound : ∀ᵐ ω ∂P, ∀ t, ‖G ω t‖ ≤ D := hBound.mono fun ω hω t => by
    rw [show G ω t = F ω t/w t from rfl,norm_div,Real.norm_of_nonneg (hw₀ t).le]
    exact (div_le_iff₀ (hw₀ t)).2 (hω t)
  have hGMom (t : T) : eLpNorm (fun ω => G ω t) p P ≤ ENNReal.ofReal B := by
    have hEq : (fun ω => G ω t) = (w t)⁻¹ • (fun ω => F ω t) := by
      funext ω
      dsimp only [G,Pi.smul_apply,smul_eq_mul,div_eq_mul_inv]
      ring
    rw [hEq,eLpNorm_const_smul,← ofReal_norm_eq_enorm,Real.norm_of_nonneg (inv_nonneg.mpr (hw₀ t).le)]
    refine (mul_le_mul_left' (hMom t) _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (hw₀ t).le)]
    congr 1
    field_simp [(hw₀ t).ne'] <;> ring
  have hEq (ω : Ω) : (∫ t,G ω t ∂ν) = ∫ t,F ω t ∂μ := by
    rw [show ν = μ.withDensity (fun t => ENNReal.ofReal (w t)) from rfl,
      integral_withDensity_eq_integral_toReal_smul hw.ennreal_ofReal
        (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    refine ae_of_all _ fun t => ?_
    change (ENNReal.ofReal (w t)).toReal • G ω t = F ω t
    rw [ENNReal.toReal_ofReal (hw₀ t).le,smul_eq_mul,show G ω t = F ω t/w t from rfl,mul_div_cancel₀ _ (hw₀ t).ne']
  have hAbs (t : T) : eLpNorm (fun ω => |G ω t|) p P ≤ ENNReal.ofReal B := by
    rw [show eLpNorm (fun ω => |G ω t|) (↑p) P = eLpNorm (fun ω => G ω t) (↑p) P by
      simpa only [Real.norm_eq_abs] using (eLpNorm_norm (p := (p:ℝ≥0∞)) (μ := P) (fun ω => G ω t))]
    exact hGMom t
  have h := eLpNorm_integral_le_of_uniform P ν (fun ω t => |G ω t|) (continuous_abs.measurable.comp hGm)
    (fun ω t => abs_nonneg (G ω t)) hB
    (hGBound.mono fun ω hω t => by simpa only [Real.norm_eq_abs] using hω t) hp hAbs
  have hν' : ν.real univ = ∫ t,w t ∂μ := by
    rw [Measure.real_def,hν,ENNReal.toReal_ofReal (integral_nonneg (fun t => (hw₀ t).le))]
  rw [hν'] at h
  have hLe : eLpNorm (fun ω => ∫ t,G ω t ∂ν) p P ≤
      eLpNorm (fun ω => ∫ t,|G ω t| ∂ν) p P := by
    apply eLpNorm_mono_ae
    exact ae_of_all _ fun ω =>
      (norm_integral_le_integral_norm (f := G ω)).trans (by
        rw [Real.norm_of_nonneg (integral_nonneg (fun t => abs_nonneg (G ω t)))]; simp [Real.norm_eq_abs])
  simpa only [hEq] using hLe.trans h

end FixedMass
