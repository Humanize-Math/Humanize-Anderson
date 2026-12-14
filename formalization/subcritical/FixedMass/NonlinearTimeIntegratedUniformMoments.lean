import FixedMass.NonlinearUnboundedSpatialMoments
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Uniform integrable sample moments pass to an exact time integral. -/

open Filter Function MeasureTheory Set
open scoped ENNReal Interval

noncomputable section
namespace FixedMass

theorem integral_abs_nonlinearTimeIntegrated_pow_le_of_uniform_moments
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Ω → ℝ → ℝ) (hF : Measurable (uncurry F)) {B a b : ℝ} (hB : 0 ≤ B)
    (hab : a ≤ b) {p : ℕ} (hp : 0 < p)
    (hMom : ∀ t ∈ Ioc a b, Integrable (fun ω ↦ |F ω t|^p) μ ∧
      (∫ ω, |F ω t|^p ∂μ) ≤ B^p) :
    Integrable (fun ω ↦ |∫ t in a..b, F ω t|^p) μ ∧
      (∫ ω, |∫ t in a..b, F ω t|^p ∂μ) ≤ ((b-a)*B)^p := by
  let ν := (volume : Measure ℝ).restrict (Ioc a b)
  letI : IsFiniteMeasure ν := ⟨by
    dsimp only [ν]
    rw [Measure.restrict_apply_univ,Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top⟩
  let G (ω : Ω) (t : ℝ) := (Ioc a b).indicator (F ω) t
  have hG : Measurable (uncurry G) := hF.indicator (measurableSet_Ioc.preimage measurable_snd)
  have hGP (t : ℝ) : Integrable (fun ω ↦ |G ω t|^p) μ ∧ (∫ ω, |G ω t|^p ∂μ) ≤ B^p := by
    by_cases h : t ∈ Ioc a b
    · simpa only [G,indicator_of_mem h] using hMom t h
    · simpa only [G,indicator_of_not_mem h,abs_zero,zero_pow hp.ne',integrable_zero,integral_zero,true_and]
        using pow_nonneg hB p
  have h := integral_abs_nonlinearWeightedSpatialAverage_pow_le_of_uniform_moments μ ν G hG hB hp hGP
  have hMass : ν.real univ = b-a := by
    rw [Measure.real_def,Measure.restrict_apply_univ,Real.volume_Ioc,ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
  have hEq (ω : Ω) : (∫ t, G ω t ∂ν) = ∫ t in a..b, F ω t := by
    rw [intervalIntegral.integral_of_le hab]
    exact integral_congr_ae ((ae_restrict_mem measurableSet_Ioc).mono fun _ ht ↦ indicator_of_mem ht _)
  simpa only [hEq,hMass] using h

end FixedMass
