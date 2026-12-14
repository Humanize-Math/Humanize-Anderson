import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Complex.Basic

/-! Weighted vertical contour identity in v9, §10.4. The real-axis
weight only needs right derivatives in the integration by parts. -/

open Filter Function MeasureTheory Set
open scoped Interval Topology

namespace FixedMass

theorem integral_mul_rightDeriv_eq_neg {w w' f f' : ℝ → ℂ}
    (hw : Continuous w) (hf : ∀ t, HasDerivAt f (f' t) t)
    (hw' : ∀ t, HasDerivWithinAt w (w' t) (Ioi t) t)
    (hL : Integrable (fun t ↦ w' t * f t))
    (hR : Integrable (fun t ↦ w t * f' t))
    (hMax : Tendsto (fun t ↦ w t * f t) atTop (𝓝 0))
    (hMin : Tendsto (fun t ↦ w t * f t) atBot (𝓝 0)) :
    (∫ t, w t * f' t) = -∫ t, w' t * f t := by
  have hS : Integrable (fun t ↦ w' t * f t + w t * f' t) := hL.add hR
  have hDeriv (t : ℝ) :
      HasDerivWithinAt (fun x ↦ w x * f x) (w' t * f t + w t * f' t) (Ioi t) t :=
    (hw' t).mul (hf t).hasDerivWithinAt
  have hCont : Continuous (fun t ↦ w t * f t) :=
    hw.mul (continuous_iff_continuousAt.mpr fun t ↦ (hf t).continuousAt)
  have hEq (u : ℝ) :
      ∫ t in -u..u, w' t * f t + w t * f' t = w u * f u - w (-u) * f (-u) :=
    intervalIntegral.integral_eq_sub_of_hasDeriv_right hCont.continuousOn
      (fun t _ ↦ hDeriv t) hS.intervalIntegrable
  have hT := intervalIntegral_tendsto_integral hS tendsto_neg_atTop_atBot tendsto_id
  have hZero : Tendsto (fun u : ℝ ↦ ∫ t in -u..u, w' t * f t + w t * f' t) atTop (𝓝 0) := by
    simpa only [hEq, sub_zero] using hMax.sub (hMin.comp tendsto_neg_atTop_atBot)
  have h := tendsto_nhds_unique hT hZero
  rw [integral_add hL hR] at h
  exact eq_neg_of_add_eq_zero_right h

/-- Shift the analytic factor by one unit in the imaginary direction,
keeping the real weight on the real axis. The result also applies to a
complex weight containing the linear white-noise phase. -/
theorem gaussian_vertical_weight_identity (w w' : ℝ → ℂ)
    (F H : ℝ → ℝ → ℂ)
    (hw : Continuous w) (hw' : ∀ t, HasDerivWithinAt w (w' t) (Ioi t) t)
    (hX : ∀ t y, y ∈ Icc (0 : ℝ) 1 → HasDerivAt (fun x ↦ F x y) (H t y) t)
    (hY : ∀ t y, y ∈ Icc (0 : ℝ) 1 →
      HasDerivAt (F t) (Complex.I * H t y) y)
    (hYint : ∀ t, IntervalIntegrable (fun y ↦ Complex.I * H t y) volume 0 1)
    (hR : ∀ y ∈ Icc (0 : ℝ) 1, Integrable (fun t ↦ w t * H t y))
    (hL : ∀ y ∈ Icc (0 : ℝ) 1, Integrable (fun t ↦ w' t * F t y))
    (hMax : ∀ y ∈ Icc (0 : ℝ) 1, Tendsto (fun t ↦ w t * F t y) atTop (𝓝 0))
    (hMin : ∀ y ∈ Icc (0 : ℝ) 1, Tendsto (fun t ↦ w t * F t y) atBot (𝓝 0))
    (hProd : Integrable (fun z : ℝ × ℝ ↦ w z.1 * H z.1 z.2)
      ((volume : Measure ℝ).prod ((volume : Measure ℝ).restrict (Ioc 0 1))))
    (h₀ : Integrable (fun t ↦ w t * F t 0)) (h₁ : Integrable (fun t ↦ w t * F t 1)) :
    (∫ t, w t * F t 0) = (∫ t, w t * F t 1) +
      Complex.I * ∫ y in Ioc (0 : ℝ) 1, ∫ t, w' t * F t y := by
  let v : Measure ℝ := volume.restrict (Ioc 0 1)
  have hV (t : ℝ) :
      w t * F t 1 - w t * F t 0 = Complex.I * ∫ y, w t * H t y ∂v := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y hy ↦ hY t y (by simpa only [uIcc_of_le zero_le_one] using hy)) (hYint t)
    rw [intervalIntegral.integral_of_le zero_le_one, integral_const_mul] at h
    rw [integral_const_mul, ← mul_sub, ← h]
    ring
  have hInt : (∫ t, w t * F t 1) - (∫ t, w t * F t 0) =
      Complex.I * ∫ y, (∫ t, w t * H t y) ∂v := by
    rw [← integral_sub h₁ h₀]
    simp only [hV]
    rw [integral_const_mul]
    congr 1
    exact integral_integral_swap hProd
  have hA : (∫ y, (∫ t, w t * H t y) ∂v) = -∫ y, (∫ t, w' t * F t y) ∂v := by
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
      (measurableSet_Ioc : MeasurableSet (Ioc (0 : ℝ) 1))] with y hy
    have h := mem_Icc_of_Ioc hy
    exact integral_mul_rightDeriv_eq_neg hw (fun t ↦ hX t y h) hw'
      (hL y h) (hR y h) (hMax y h) (hMin y h)
  rw [hA, mul_neg] at hInt
  have h := congrArg Neg.neg hInt
  rw [neg_sub, neg_neg] at h
  exact sub_eq_iff_eq_add'.mp h

end FixedMass
