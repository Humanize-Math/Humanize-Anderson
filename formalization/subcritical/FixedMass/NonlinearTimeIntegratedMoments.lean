import FixedMass.NonlinearWeightedSpatialMoments
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! The moment estimate is preserved when a physical cell is integrated
over an interval of fixed screening and comparable radii. -/

open Filter Function MeasureTheory Set
open scoped BigOperators ENNReal Interval

noncomputable section
namespace FixedMass

set_option maxHeartbeats 850000 in
theorem integral_abs_nonlinearTimeIntegrated_pow_le
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Ω → ℝ → ℝ) (hF : Measurable (uncurry F)) {B D a b : ℝ} (hB : 0 ≤ B)
    (hD : 0 ≤ D) (hab : a ≤ b)
    (hBound : ∀ᵐ ω ∂P, ∀ t ∈ Ioc a b, |F ω t| ≤ D) {n : ℕ} (hn : 0 < n)
    (hMom : ∀ t ∈ Ioc a b, (∫ ω, |F ω t|^n ∂P) ≤ B^n) :
    Integrable (fun ω ↦ |∫ t in a..b, F ω t|^n) P ∧
      (∫ ω, |∫ t in a..b, F ω t|^n ∂P) ≤ ((b-a)*B)^n := by
  let ν := (volume : Measure ℝ).restrict (Ioc a b)
  letI : IsFiniteMeasure ν := ⟨by
    dsimp only [ν]
    rw [Measure.restrict_apply_univ,Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top⟩
  let G (ω : Ω) (t : ℝ) := (Ioc a b).indicator (F ω) t
  have hG : Measurable (uncurry G) := hF.indicator (measurableSet_Ioc.preimage measurable_snd)
  have hG₀ : ∀ᵐ ω ∂P, ∀ t, |G ω t| ≤ D := by
    filter_upwards [hBound] with ω hω t
    by_cases h : t ∈ Ioc a b
    · rw [show G ω t = F ω t from indicator_of_mem h _]
      exact hω t h
    · simp only [G,indicator_of_not_mem h,abs_zero,hD]
  have hGP (t : ℝ) : (∫ ω, |G ω t|^n ∂P) ≤ B^n := by
    by_cases h : t ∈ Ioc a b
    · simp only [G,indicator_of_mem h]
      exact hMom t h
    · simp only [G,indicator_of_not_mem h,abs_zero,zero_pow hn.ne',integral_zero]
      exact pow_nonneg hB _
  have h := integral_abs_nonlinearWeightedSpatialAverage_pow_le P ν G hG hB hG₀ hn hGP
  have hMass : ν.real univ = b-a := by
    rw [Measure.real_def,Measure.restrict_apply_univ,Real.volume_Ioc,ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
  have hEq (ω : Ω) : (∫ t, G ω t ∂ν) = ∫ t in a..b, F ω t := by
    rw [intervalIntegral.integral_of_le hab]
    refine integral_congr_ae ((ae_restrict_mem measurableSet_Ioc).mono fun _ ht ↦ ?_)
    exact indicator_of_mem ht _
  simpa only [hEq,hMass] using h

end FixedMass
