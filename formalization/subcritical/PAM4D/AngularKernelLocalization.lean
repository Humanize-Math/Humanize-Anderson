import PAM4D.TorusResidualInversion

/-! Time localization of the actual causal kernel is multiplication
before the Fourier transform, hence the same angular convolution as
the residual estimate. -/

open Filter Function MeasureTheory Set VectorFourier
open scoped BigOperators ENNReal FourierTransform

noncomputable section

namespace PAM4D

private def angularPhase (τ t : ℝ) : ℂ := Complex.exp ((-(τ*t) : ℝ) * Complex.I)

private theorem angularPhase_norm (τ t : ℝ) : ‖angularPhase τ t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private theorem angularPhase_shift (σ τ t : ℝ) :
    angularPhase σ t * angularPhase (-τ) t = angularPhase (σ - τ) t := by
  unfold angularPhase
  rw [← Complex.exp_add]
  apply congrArg Complex.exp
  push_cast
  ring

theorem angularFourier_integrable_of_fourier_integrable {φ : ℝ → ℂ} (hφ : Integrable (𝓕 φ)) :
    Integrable (angularFourier φ) := by
  have hNZ : (2 * Real.pi)⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero)
  have h := hφ.comp_mul_left' hNZ
  change Integrable (fun τ => 𝓕 φ (τ / (2 * Real.pi)))
  simpa only [div_eq_mul_inv, mul_comm] using h

theorem inverseAngularKernel_angularFourier_eq {φ : ℝ → ℂ}
    (hφc : Continuous φ) (hφ : Integrable φ) (hHat : Integrable (𝓕 φ)) (t : ℝ) :
    inverseAngularKernel (angularFourier φ) t = φ t := by
  let F (τ : ℝ) := angularPhase (-τ) t * angularFourier φ τ
  change ((2 * (Real.pi : ℂ))⁻¹ : ℂ) • (∫ τ, F τ) = φ t
  calc
    _ = ∫ k, F ((2 * Real.pi)*k) := by
      rw [Measure.integral_comp_mul_left, abs_of_nonneg (by positivity), Complex.real_smul, smul_eq_mul]
      push_cast
      rfl
    _ = 𝓕⁻ (𝓕 φ) t := by
      rw [Real.fourierIntegralInv_eq_fourierIntegral_neg, Real.fourierIntegral_real_eq_integral_exp_smul]
      apply integral_congr_ae
      filter_upwards with k
      have hEq : (2 * Real.pi) * k / (2 * Real.pi) = k := by field_simp [Real.pi_ne_zero]
      simp only [F, angularFourier, hEq, angularPhase, smul_eq_mul]
      congr 3
      push_cast
      ring
    _ = _ := congrFun (hφc.fourier_inversion hφ hHat) t

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
theorem angularKernelFourier_stronglyMeasurable {F : ℝ → H} (hF : StronglyMeasurable F) :
    StronglyMeasurable (angularKernelFourier F) := by
  have hP : Continuous (fun z : ℝ × ℝ => angularPhase z.1 z.2) := by
    unfold angularPhase
    fun_prop
  exact (hP.stronglyMeasurable.smul (hF.comp_measurable measurable_snd)).integral_prod_right'

/-- Localizing an integrable time-domain kernel acts by angular
convolution with the time cutoff's Fourier transform. -/
theorem angularKernelFourier_smul_cutoff {F : ℝ → H} {φ : ℝ → ℂ}
    (hF : Integrable F) (hφc : Continuous φ) (hφ : Integrable φ) (hHat : Integrable (𝓕 φ)) (σ : ℝ) :
    angularKernelFourier (fun t => φ t • F t) σ =
      localizedAngularConvolution (angularFourier φ) (angularKernelFourier F) σ := by
  let a := angularFourier φ
  let c : ℂ := (2 * Real.pi)⁻¹
  have ha : Integrable a := angularFourier_integrable_of_fourier_integrable hHat
  let G (t τ : ℝ) := (angularPhase σ t * angularPhase (-τ) t * a τ) • F t
  have hσ : Continuous (angularPhase σ) := by unfold angularPhase; fun_prop
  have hτ : Continuous (fun z : ℝ × ℝ => angularPhase (-z.2) z.1) := by unfold angularPhase; fun_prop
  have hG : Integrable (fun z : ℝ × ℝ => G z.1 z.2) ((volume : Measure ℝ).prod volume) := by
    refine (hF.norm.mul_prod ha.norm).mono'
      ((((hσ.comp continuous_fst).aestronglyMeasurable.mul hτ.aestronglyMeasurable).mul
        ha.aestronglyMeasurable.snd).smul hF.aestronglyMeasurable.fst) ?_
    filter_upwards with z
    simp only [G, norm_smul, norm_mul, angularPhase_norm, one_mul, mul_comm, le_rfl]
  have hOuter (t : ℝ) : angularPhase σ t • (φ t • F t) = c • ∫ τ, G t τ := by
    rw [← inverseAngularKernel_angularFourier_eq hφc hφ hHat t]
    change angularPhase σ t • ((c • ∫ τ, angularPhase (-τ) t • a τ) • F t) = _
    calc
      _ = ((angularPhase σ t * c) * (∫ τ, angularPhase (-τ) t • a τ)) • F t := by
        simp only [smul_smul, smul_eq_mul, mul_assoc]
      _ = _ := by
        rw [← integral_const_mul, ← integral_smul_const, ← integral_smul]
        apply integral_congr_ae
        filter_upwards with τ
        simp only [G, smul_smul, smul_eq_mul]
        congr 1
        ring
  have hInner (τ : ℝ) : (∫ t, G t τ) = a τ • angularKernelFourier F (σ - τ) := by
    change _ = _ • ∫ t, angularPhase (σ-τ) t • F t
    rw [← integral_smul]
    apply integral_congr_ae
    filter_upwards with t
    simp only [G, angularPhase_shift, smul_smul, mul_comm]
  change (∫ t, angularPhase σ t • (φ t • F t)) =
    c • ∫ τ, a (σ-τ) • angularKernelFourier F τ
  simp_rw [hOuter, integral_smul]
  rw [integral_integral_swap hG]
  simp_rw [hInner]
  congr 1
  rw [← integral_sub_left_eq_self (fun τ => a τ • angularKernelFourier F (σ-τ)) volume σ]
  simp only [sub_sub_cancel]

end PAM4D
