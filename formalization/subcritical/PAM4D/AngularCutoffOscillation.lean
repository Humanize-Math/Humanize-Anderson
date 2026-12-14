import PAM4D.SmoothCutoffFourier
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Mean-square continuity of translated angular cutoffs
-/

open Filter Function MeasureTheory Set VectorFourier
open scoped FourierTransform Topology

noncomputable section
namespace PAM4D

private theorem inverse_quadratic_shift_le (v t : ℝ) (hv : |v| ≤ 1) :
    (1 + (t + v) ^ 2)⁻¹ ≤ 3 * (1 + t ^ 2)⁻¹ := by
  have hv' : v ^ 2 ≤ 1 := by simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg v) hv 2
  have h : 1 + t ^ 2 ≤ 3 * (1 + (t + v) ^ 2) := by
    nlinarith only [sq_nonneg (t + 2 * v), hv', sq_nonneg (t + v)]
  rw [← div_eq_mul_inv, ← one_div]
  exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by simpa only [one_mul] using h)

/-- The L¹ oscillation of translates of the actual smooth angular
cutoff tends to zero, with an explicit inverse-quadratic dominating
function on the common unit neighborhood of the translation. -/
theorem angularFourier_translate_L1_tendsto_zero {ψ : ℝ → ℂ}
    (hψ : ContDiff ℝ 2 ψ) (hSupp : HasCompactSupport ψ) :
    Tendsto (fun v : ℝ ↦ ∫ t : ℝ, ‖angularFourier ψ (t + v) - angularFourier ψ t‖)
      (𝓝 0) (𝓝 0) := by
  let a := angularFourier ψ
  have hI : Integrable ψ := hψ.continuous.integrable_of_hasCompactSupport hSupp
  have ha : Continuous a := by
    unfold a angularFourier
    exact (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hI).comp
      (continuous_id.div_const _)
  obtain ⟨C,hC,hb⟩ := angularFourier_quadratic_bound hψ hSupp
  let B (t : ℝ) := 4 * C * (1 + t ^ 2)⁻¹
  have hB : Integrable B := integrable_inv_one_add_sq.const_mul _
  have hNear : ∀ᶠ v : ℝ in 𝓝 0, |v| ≤ 1 :=
    (continuous_abs.continuousAt.eventually (Iio_mem_nhds (show |(0 : ℝ)| < 1 by norm_num))).mono
      (fun _ hv ↦ hv.le)
  have hBound : ∀ᶠ v in 𝓝 (0 : ℝ), ∀ᵐ t : ℝ, ‖‖a (t + v) - a t‖‖ ≤ B t := by
    filter_upwards [hNear] with v hv
    exact .of_forall fun t ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      calc
        _ ≤ ‖a (t + v)‖ + ‖a t‖ := norm_sub_le _ _
        _ ≤ C * (1 + (t + v) ^ 2)⁻¹ + C * (1 + t ^ 2)⁻¹ := add_le_add (hb _) (hb _)
        _ ≤ C * (3 * (1 + t ^ 2)⁻¹) + C * (1 + t ^ 2)⁻¹ :=
          add_le_add_right (mul_le_mul_of_nonneg_left (inverse_quadratic_shift_le v t hv) hC) _
        _ = B t := by dsimp [B]; ring
  have hConv (t : ℝ) : Tendsto (fun v : ℝ ↦ ‖a (t + v) - a t‖) (𝓝 0) (𝓝 0) := by
    have h : Continuous (fun v : ℝ ↦ ‖a (t + v) - a t‖) :=
      ((ha.comp (continuous_const.add continuous_id)).sub continuous_const).norm
    have h₀ := h.continuousAt (x := 0)
    rw [ContinuousAt] at h₀
    simpa only [add_zero, sub_self, norm_zero] using h₀
  have h := tendsto_integral_filter_of_dominated_convergence B
    (Eventually.of_forall fun v : ℝ ↦
      ((ha.comp (continuous_id.add continuous_const)).sub ha).norm.aestronglyMeasurable)
    hBound hB (Eventually.of_forall hConv)
  simpa only [integral_zero] using h

end PAM4D
