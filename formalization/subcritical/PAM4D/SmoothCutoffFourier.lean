import PAM4D.AngularKernelLocalization
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Compactly supported twice differentiable cutoffs have integrable
Fourier transforms, including the exponential factor from Laplace
inversion. -/

open Filter Function MeasureTheory Set VectorFourier
open scoped BigOperators ENNReal FourierTransform

noncomputable section

namespace PAM4D

private theorem angularFourier_deriv_eq {ψ : ℝ → ℂ} (hψ : Differentiable ℝ ψ)
    (hi : Integrable ψ) (hid : Integrable (deriv ψ)) (τ : ℝ) :
    angularFourier (deriv ψ) τ = (τ : ℂ) * Complex.I * angularFourier ψ τ := by
  have h := congrFun (Real.fourierIntegral_deriv hi hψ hid) (τ / (2 * Real.pi))
  unfold angularFourier
  rw [h, smul_eq_mul]
  congr 1
  push_cast
  field_simp [Real.pi_ne_zero]
  ring

private theorem angularFourier_norm_le_integral_norm' (f : ℝ → ℂ) (τ : ℝ) :
    ‖angularFourier f τ‖ ≤ ∫ t, ‖f t‖ := by
  rw [angularFourier_integral]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  apply integral_congr_ae
  filter_upwards with t
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

theorem angularFourier_quadratic_bound {ψ : ℝ → ℂ}
    (hψ : ContDiff ℝ 2 ψ) (hSupp : HasCompactSupport ψ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ, ‖angularFourier ψ τ‖ ≤ C * (1 + τ ^ 2)⁻¹ := by
  have hψ₁ := hψ.of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)
  have hψ' : ContDiff ℝ 1 (deriv ψ) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((1 : WithTop ℕ∞) + 1) ψ from hψ)).2.2
  have hi : Integrable ψ := hψ.continuous.integrable_of_hasCompactSupport hSupp
  have hid : Integrable (deriv ψ) := hψ'.continuous.integrable_of_hasCompactSupport hSupp.deriv
  have hidd : Integrable (deriv (deriv ψ)) :=
    (hψ'.continuous_deriv le_rfl).integrable_of_hasCompactSupport hSupp.deriv.deriv
  let C₀ := ∫ t, ‖ψ t‖
  let C₂ := ∫ t, ‖deriv (deriv ψ) t‖
  refine ⟨C₀ + C₂, add_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)
    (integral_nonneg fun _ ↦ norm_nonneg _), fun τ ↦ ?_⟩
  have hτ (f : ℝ → ℂ) (hd : Differentiable ℝ f) (hf : Integrable f) (hfd : Integrable (deriv f)) :
      ‖angularFourier (deriv f) τ‖ = |τ| * ‖angularFourier f τ‖ := by
    rw [angularFourier_deriv_eq hd hf hfd τ, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs]
  have h0 := angularFourier_norm_le_integral_norm' ψ τ
  have h2 := angularFourier_norm_le_integral_norm' (deriv (deriv ψ)) τ
  rw [hτ (deriv ψ) (hψ'.differentiable le_rfl) hid hidd, hτ ψ (hψ₁.differentiable le_rfl) hi hid,
    ← mul_assoc, ← pow_two, sq_abs] at h2
  change ‖angularFourier ψ τ‖ ≤ (C₀ + C₂) * (1 + τ ^ 2)⁻¹
  rw [← div_eq_mul_inv]
  apply (le_div_iff₀ (by positivity)).mpr
  rw [mul_comm, add_mul, one_mul]
  exact add_le_add h0 h2

theorem angularFourier_integrable_of_contDiff_two {ψ : ℝ → ℂ}
    (hψ : ContDiff ℝ 2 ψ) (hSupp : HasCompactSupport ψ) : Integrable (angularFourier ψ) := by
  have hψ₁ := hψ.of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)
  obtain ⟨_,_,_,hSm,_⟩ := angularFourier_timeCutoff_bound hψ₁ hSupp
  obtain ⟨C,_,hb⟩ := angularFourier_quadratic_bound hψ hSupp
  exact Integrable.mono' (integrable_inv_one_add_sq.const_mul C) hSm.aestronglyMeasurable (.of_forall hb)

theorem fourier_integrable_of_contDiff_two {ψ : ℝ → ℂ}
    (hψ : ContDiff ℝ 2 ψ) (hSupp : HasCompactSupport ψ) : Integrable (𝓕 ψ) :=
  (integrable_comp_div_iff (𝓕 ψ) (mul_ne_zero (by norm_num) Real.pi_ne_zero)).mp
    (angularFourier_integrable_of_contDiff_two hψ hSupp)

theorem laplaceTimeCutoff_fourier_integrable {χ : ℝ → ℂ}
    (hχ : ContDiff ℝ 2 χ) (hSupp : HasCompactSupport χ) :
    Continuous (fun t : ℝ => Complex.exp (t : ℂ) * χ t) ∧
      Integrable (fun t : ℝ => Complex.exp (t : ℂ) * χ t) ∧
      Integrable (𝓕 (fun t : ℝ => Complex.exp (t : ℂ) * χ t)) := by
  have hexp : ContDiff ℝ 2 (fun t : ℝ => Complex.exp (t : ℂ)) :=
    Complex.contDiff_exp.comp Complex.ofRealCLM.contDiff
  have h := hexp.mul hχ
  exact ⟨h.continuous, h.continuous.integrable_of_hasCompactSupport hSupp.mul_left,
    fourier_integrable_of_contDiff_two h hSupp.mul_left⟩

end PAM4D
