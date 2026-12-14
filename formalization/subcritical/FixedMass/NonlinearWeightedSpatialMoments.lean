import FixedMass.RoughIntegralMoments
import FixedMass.RegionalProductAverageMoments

/-! Signed spatial averaging of nonlinear coefficients against a
finite deterministic weight, with the exact total spatial mass. -/

open Filter Function MeasureTheory Set
open scoped BigOperators ENNReal

noncomputable section
namespace FixedMass

set_option maxHeartbeats 1300000 in
theorem integral_abs_nonlinearWeightedSpatialAverage_pow_le
    {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) (ν : Measure T) [IsProbabilityMeasure P] [IsFiniteMeasure ν]
    (F : Ω → T → ℝ) (hF : Measurable (uncurry F)) {B D : ℝ} (hB : 0 ≤ B)
    (hBound : ∀ᵐ ω ∂P, ∀ x, |F ω x| ≤ D) {n : ℕ} (hn : 0 < n)
    (hMom : ∀ x, (∫ ω, |F ω x|^n ∂P) ≤ B^n) :
    Integrable (fun ω ↦ |∫ x, F ω x ∂ν|^n) P ∧
      (∫ ω, |∫ x, F ω x ∂ν|^n ∂P) ≤ (ν.real univ*B)^n := by
  let Z (ω : Ω) : ℝ := |∫ x, F ω x ∂ν|
  let F' (ω : Ω) (x : T) : ℝ := |F ω x|
  let Y (ω : Ω) := ∫ x, F' ω x ∂ν
  have hF'm : Measurable (uncurry F') := by simpa only [F',uncurry,Real.norm_eq_abs] using hF.norm
  have hFm (x : T) : Measurable (fun ω ↦ F' ω x) :=
    hF'm.comp (measurable_id.prodMk measurable_const)
  have hZm : Measurable Z := by
    simpa only [Z,uncurry,Real.norm_eq_abs] using
      (hF.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable.norm
  have hZ₀ (ω : Ω) : 0 ≤ Z ω := abs_nonneg _
  have hY₀ (ω : Ω) : 0 ≤ Y ω := integral_nonneg fun _ ↦ abs_nonneg _
  have hZBound : ∀ᵐ ω ∂P, Z ω ≤ D*ν.real univ := hBound.mono fun ω hω ↦ by
    simpa only [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const (μ := ν) (f := F ω)
      (ae_of_all _ fun x ↦ by simpa only [Real.norm_eq_abs] using hω x)
  have hF'I (x : T) : Integrable (fun ω ↦ (F' ω x)^n) P :=
    (integrable_const (D^n)).mono' ((hFm x).pow_const _).aestronglyMeasurable
      (hBound.mono fun ω hω ↦ by
        rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg (F ω x)) _)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hω x) _)
  have hZI : Integrable (fun ω ↦ (Z ω)^n) P :=
    (integrable_const ((D*ν.real univ)^n)).mono' (hZm.pow_const _).aestronglyMeasurable
      (hZBound.mono fun ω hω ↦ by
        rw [Real.norm_of_nonneg (pow_nonneg (hZ₀ ω) _)]
        exact pow_le_pow_left₀ (hZ₀ ω) hω _)
  have hZY : eLpNorm Z n P ≤ eLpNorm Y n P := eLpNorm_mono_ae
    (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (hZ₀ ω),Real.norm_of_nonneg (hY₀ ω)]
      simpa only [Z,Y,F',Real.norm_eq_abs] using norm_integral_le_integral_norm (F ω) (μ := ν))
  have hY : eLpNorm Y n P ≤ ENNReal.ofReal (ν.real univ*B) :=
    eLpNorm_integral_le_of_uniform P ν F' hF'm (fun _ _ ↦ abs_nonneg _) hB hBound hn
      (fun x ↦ (eLpNorm_nonneg_nat_le_iff P (fun ω ↦ abs_nonneg (F ω x)) hB hn (hF'I x)).2 (hMom x))
  exact ⟨hZI,(eLpNorm_nonneg_nat_le_iff P hZ₀ (mul_nonneg measureReal_nonneg hB) hn hZI).1 (hZY.trans hY)⟩

end FixedMass
