import PAM4D.Mass
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.Ring

/-!
# Tested inversion on the parabolic Laplace line

The paper uses angular frequency and the inversion line with real part
one. Testing first lets one invert a single resolvent multiplier even when
that multiplier is only square-integrable in frequency.
-/

open MeasureTheory Set VectorFourier
open scoped BigOperators FourierTransform

noncomputable section

namespace PAM4D

/-- Fourier transform in the paper's angular-frequency convention. -/
def angularFourier (f : ℝ → ℂ) (τ : ℝ) : ℂ :=
  𝓕 f (τ / (2 * Real.pi))

theorem angularFourier_integral (f : ℝ → ℂ) (τ : ℝ) :
    angularFourier f τ = ∫ t : ℝ, Complex.exp ((-(τ * t) : ℝ) * Complex.I) * f t := by
  rw [angularFourier, Real.fourierIntegral_real_eq_integral_exp_smul]
  apply integral_congr_ae
  filter_upwards with t
  have h : (-2 * Real.pi * t * (τ / (2 * Real.pi))) = -(τ * t) := by
    field_simp [Real.pi_ne_zero]
    ring
  rw [h, smul_eq_mul]

/-- The tested inverse Fourier transform, in the unscaled convention
of mathlib. Only the test transform needs to be integrable in frequency. -/
theorem fourier_tested_inverse {f φ : ℝ → ℂ} (hf : Integrable f)
    (hφc : Continuous φ) (hφ : Integrable φ) (hφhat : Integrable (𝓕 φ)) :
    (∫ t, f t * φ t) = ∫ k, 𝓕 f k * 𝓕 φ (-k) := by
  let g : ℝ → ℂ := 𝓕⁻ φ
  have hNeg : MeasurePreserving (fun k : ℝ ↦ -k) volume volume :=
    Measure.measurePreserving_neg volume
  have hg : Integrable g := by
    have hg' := (hNeg.integrable_comp hφhat.aestronglyMeasurable).mpr hφhat
    have he : g = 𝓕 φ ∘ (fun k : ℝ ↦ -k) :=
      funext (Real.fourierIntegralInv_eq_fourierIntegral_neg φ)
    rw [he]
    exact hg'
  have hF : 𝓕 g = φ := hφc.fourier_inversion_inv hφ hφhat
  have hflip := integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
    Real.continuous_fourierChar continuous_inner hf hg
  rw [flip_innerₗ] at hflip
  change (∫ k, (𝓕 f k) • g k) = ∫ t, f t • 𝓕 g t at hflip
  rw [hF] at hflip
  simpa only [smul_eq_mul, g, Real.fourierIntegralInv_eq_fourierIntegral_neg] using hflip.symm

/-- Tested inverse Fourier transform with the paper's factor `(2π)⁻¹`. -/
theorem angularFourier_tested_inverse {f φ : ℝ → ℂ} (hf : Integrable f)
    (hφc : Continuous φ) (hφ : Integrable φ) (hφhat : Integrable (𝓕 φ)) :
    (∫ t, f t * φ t) =
      (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ∫ τ, angularFourier f τ * angularFourier φ (-τ) := by
  let G (τ : ℝ) := angularFourier f τ * angularFourier φ (-τ)
  have hscale : (∫ k, G ((2 * Real.pi) * k)) =
      (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ∫ τ, G τ := by
    rw [Measure.integral_comp_mul_left, abs_of_nonneg (by positivity), Complex.real_smul]
  rw [← hscale, fourier_tested_inverse hf hφc hφ hφhat]
  apply integral_congr_ae
  filter_upwards with k
  have he : (2 * Real.pi) * k / (2 * Real.pi) = k := by
    field_simp [Real.pi_ne_zero]
  have hen : -((2 * Real.pi) * k) / (2 * Real.pi) = -k := by rw [neg_div, he]
  simp only [G, angularFourier, he, hen]

/-- Positive-time exponential used for a single damped spectral mode. -/
def causalDecay (a : ℝ) : ℝ → ℂ :=
  (Ioi (0 : ℝ)).indicator (fun t ↦ Complex.exp (-(a : ℂ) * t))

theorem causalDecay_integrable {a : ℝ} (ha : 0 < a) : Integrable (causalDecay a) := by
  rw [causalDecay, integrable_indicator_iff measurableSet_Ioi]
  apply integrableOn_exp_mul_complex_Ioi
  simpa using ha

theorem angularFourier_causalDecay {a : ℝ} (ha : 0 < a) (τ : ℝ) :
    angularFourier (causalDecay a) τ = ((a : ℂ) + (τ : ℂ) * Complex.I)⁻¹ := by
  rw [angularFourier_integral]
  let z : ℂ := (a : ℂ) + (τ : ℂ) * Complex.I
  have hz : (-z).re < 0 := by
    simpa [z, Complex.add_re, Complex.mul_re] using ha
  have he : (fun t : ℝ ↦ Complex.exp ((-(τ * t) : ℝ) * Complex.I) * causalDecay a t) =
      (Ioi (0 : ℝ)).indicator (fun t ↦ Complex.exp (-z * t)) := by
    funext t
    by_cases ht : 0 < t
    · have ht' : t ∈ Ioi (0 : ℝ) := ht
      rw [causalDecay, indicator_of_mem ht', indicator_of_mem ht', ← Complex.exp_add]
      simp only [Complex.ofReal_neg, Complex.ofReal_mul, z]
      congr 1
      ring
    · simp [causalDecay, ht]
  rw [he, integral_indicator measurableSet_Ioi, integral_exp_mul_complex_Ioi hz,
    Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div_neg_eq, one_div]

/-- Multiplication of a causal mode by the damping from the Laplace line
adds one to its rate. -/
theorem damp_causalDecay (a : ℝ) (t : ℝ) :
    Complex.exp (-(t : ℂ)) * causalDecay a t = causalDecay (1 + a) t := by
  by_cases ht : 0 < t
  · have ht' : t ∈ Ioi (0 : ℝ) := ht
    simp only [causalDecay, indicator_of_mem ht', ← Complex.exp_add, Complex.ofReal_add, Complex.ofReal_one]
    congr 1
    ring
  · simp [causalDecay, ht]

/-- Tested Bromwich inversion for a heat semigroup mode. The test on the
frequency side is the Fourier transform of the positively weighted test. -/
theorem causalDecay_laplace_line_inverse {a : ℝ} {φ : ℝ → ℂ}
    (ha : 0 ≤ a)
    (hφc : Continuous (fun t : ℝ ↦ Complex.exp (t : ℂ) * φ t))
    (hφ : Integrable (fun t : ℝ ↦ Complex.exp (t : ℂ) * φ t))
    (hφhat : Integrable (𝓕 (fun t : ℝ ↦ Complex.exp (t : ℂ) * φ t))) :
    (∫ t, causalDecay a t * φ t) =
      (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ∫ τ : ℝ,
        ((1 + (a : ℂ)) + (τ : ℂ) * Complex.I)⁻¹ *
          angularFourier (fun t : ℝ ↦ Complex.exp (t : ℂ) * φ t) (-τ) := by
  have ha' : 0 < 1 + a := by linarith
  have h := angularFourier_tested_inverse (causalDecay_integrable ha') hφc hφ hφhat
  simp_rw [angularFourier_causalDecay ha', Complex.ofReal_add, Complex.ofReal_one] at h
  refine (integral_congr_ae ?_).trans h
  filter_upwards with t
  rw [← damp_causalDecay]
  have h₀ : Complex.exp (-(t : ℂ)) * Complex.exp (t : ℂ) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  calc
    causalDecay a t * φ t = 1 * (causalDecay a t * φ t) := (one_mul _).symm
    _ = _ := by rw [← h₀]; ring

private def angularPhase (τ t : ℝ) : ℂ :=
  Complex.exp ((-(τ * t) : ℝ) * Complex.I)

private theorem angularPhase_norm (τ t : ℝ) : ‖angularPhase τ t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private theorem angularPhase_add (τ u v : ℝ) :
    angularPhase τ (u + v) = angularPhase τ u * angularPhase τ v := by
  simp only [angularPhase, ← Complex.exp_add, Complex.ofReal_neg, Complex.ofReal_mul,
    Complex.ofReal_add]
  congr 1
  ring

/-- Ordinary time convolution of two complex-valued modes. -/
def laplaceTimeConvolution (f g : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ u, f u * g (t - u)

theorem laplaceTimeConvolution_integrable {f g : ℝ → ℂ}
    (hf : Integrable f) (hg : Integrable g) :
    Integrable (laplaceTimeConvolution f g) :=
  hf.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hg

/-- Time convolution transforms to pointwise multiplication in the angular
frequency convention. The interchange is justified by joint integrability. -/
theorem angularFourier_timeConvolution {f g : ℝ → ℂ}
    (hf : Integrable f) (hg : Integrable g) (τ : ℝ) :
    angularFourier (laplaceTimeConvolution f g) τ = angularFourier f τ * angularFourier g τ := by
  let F (t u : ℝ) := angularPhase τ t * (f u * g (t - u))
  have hfg : Integrable (fun p : ℝ × ℝ ↦ f p.2 * g (p.1 - p.2)) (volume.prod volume) :=
    hf.convolution_integrand (ContinuousLinearMap.mul ℂ ℂ) hg
  have hP : Continuous (angularPhase τ) := by unfold angularPhase; fun_prop
  have hF : Integrable (fun p : ℝ × ℝ ↦ F p.1 p.2) (volume.prod volume) := by
    refine hfg.mono ((hP.comp continuous_fst).aestronglyMeasurable.mul hfg.aestronglyMeasurable) ?_
    filter_upwards with p
    simp only [F, norm_mul, angularPhase_norm, one_mul, le_rfl]
  have hshift (u : ℝ) :
      (∫ t, F t u) = (angularPhase τ u * f u) * angularFourier g τ := by
    rw [angularFourier_integral, ← integral_const_mul]
    let H (v : ℝ) := (angularPhase τ u * f u) * (angularPhase τ v * g v)
    calc
      _ = ∫ t, H (t - u) := by
        apply integral_congr_ae
        filter_upwards with t
        have h := angularPhase_add τ u (t - u)
        rw [show u + (t - u) = t by ring] at h
        change angularPhase τ t * (f u * g (t - u)) =
          (angularPhase τ u * f u) * (angularPhase τ (t - u) * g (t - u))
        rw [h]
        ring
      _ = _ := integral_sub_right_eq_self H u
  rw [angularFourier_integral]
  change (∫ t, angularPhase τ t * laplaceTimeConvolution f g t) = _
  simp_rw [laplaceTimeConvolution, ← integral_const_mul]
  change (∫ t, ∫ u, F t u) = _
  rw [integral_integral_swap hF]
  simp_rw [hshift, integral_mul_const, angularFourier_integral]
  rfl

/-- Damping a causal heat convolution is the convolution of the two damped
causal modes. This holds before integration against a temporal test. -/
theorem damp_causalTimeConvolution (a b t : ℝ) :
    Complex.exp (-(t : ℂ)) * laplaceTimeConvolution (causalDecay a) (causalDecay b) t =
      laplaceTimeConvolution (causalDecay (1 + a)) (causalDecay (1 + b)) t := by
  change Complex.exp (-(t : ℂ)) * (∫ u, causalDecay a u * causalDecay b (t - u)) =
    ∫ u, causalDecay (1 + a) u * causalDecay (1 + b) (t - u)
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with u
  rw [← damp_causalDecay, ← damp_causalDecay]
  have he : Complex.exp (-(t : ℂ)) = Complex.exp (-(u : ℂ)) *
      Complex.exp (-((t - u : ℝ) : ℂ)) := by
    rw [← Complex.exp_add, Complex.ofReal_sub]
    congr 1
    ring
  rw [he]
  ring

/-- Tested inversion of the pair of resolvent factors appearing in the
finite-mode random heat convolution. -/
theorem causalTimeConvolution_laplace_line_inverse {a b : ℝ} {φ : ℝ → ℂ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hφc : Continuous (fun t : ℝ ↦ Complex.exp (t : ℂ) * φ t))
    (hφ : Integrable (fun t : ℝ ↦ Complex.exp (t : ℂ) * φ t))
    (hφhat : Integrable (𝓕 (fun t : ℝ ↦ Complex.exp (t : ℂ) * φ t))) :
    (∫ t, laplaceTimeConvolution (causalDecay a) (causalDecay b) t * φ t) =
      (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ∫ τ : ℝ,
        ((1 + (a : ℂ)) + (τ : ℂ) * Complex.I)⁻¹ *
          ((1 + (b : ℂ)) + (τ : ℂ) * Complex.I)⁻¹ *
          angularFourier (fun t : ℝ ↦ Complex.exp (t : ℂ) * φ t) (-τ) := by
  have ha' : 0 < 1 + a := by linarith
  have hb' : 0 < 1 + b := by linarith
  have h := angularFourier_tested_inverse
    (laplaceTimeConvolution_integrable (causalDecay_integrable ha') (causalDecay_integrable hb'))
      hφc hφ hφhat
  simp_rw [angularFourier_timeConvolution (causalDecay_integrable ha') (causalDecay_integrable hb'),
    angularFourier_causalDecay ha', angularFourier_causalDecay hb', Complex.ofReal_add,
    Complex.ofReal_one] at h
  refine (integral_congr_ae ?_).trans h
  filter_upwards with t
  rw [← damp_causalTimeConvolution]
  have h₀ : Complex.exp (-(t : ℂ)) * Complex.exp (t : ℂ) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  calc
    _ = 1 * (laplaceTimeConvolution (causalDecay a) (causalDecay b) t * φ t) := (one_mul _).symm
    _ = _ := by rw [← h₀]; ring

private theorem integrable_angularPhase_mul {f : ℝ → ℂ} (hf : Integrable f) (τ : ℝ) :
    Integrable (fun t ↦ angularPhase τ t * f t) := by
  have hP : Continuous (angularPhase τ) := by unfold angularPhase; fun_prop
  refine hf.mono (hP.aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
  filter_upwards with t
  simp only [norm_mul, angularPhase_norm, one_mul, le_rfl]

private theorem angularFourier_const_mul (c : ℂ) (f : ℝ → ℂ) (τ : ℝ) :
    angularFourier (fun t ↦ c * f t) τ = c * angularFourier f τ := by
  rw [angularFourier_integral, angularFourier_integral, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  ring

private theorem angularFourier_finsetSum {J : Type*} (s : Finset J) (f : J → ℝ → ℂ)
    (hf : ∀ j ∈ s, Integrable (f j)) (τ : ℝ) :
    angularFourier (fun t ↦ ∑ j ∈ s, f j t) τ = ∑ j ∈ s, angularFourier (f j) τ := by
  simp_rw [angularFourier_integral, Finset.mul_sum]
  exact integral_finset_sum s (fun j hj ↦ integrable_angularPhase_mul (hf j hj) τ)

/-- Tested inverse Laplace transform for a finite spectral sum. This
includes the constant mode and does not require the resolvent itself to
be integrable along the inversion line. -/
theorem finiteCausalModes_laplace_line_inverse {J : Type*} (s : Finset J) (c : J → ℂ)
    (a : J → ℝ) (ha : ∀ j ∈ s, 0 ≤ a j) {φ : ℝ → ℂ}
    (hφc : Continuous (fun t : ℝ ↦ Complex.exp (t : ℂ) * φ t))
    (hφ : Integrable (fun t : ℝ ↦ Complex.exp (t : ℂ) * φ t))
    (hφhat : Integrable (𝓕 (fun t : ℝ ↦ Complex.exp (t : ℂ) * φ t))) :
    (∫ t, (∑ j ∈ s, c j * causalDecay (a j) t) * φ t) =
      (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ∫ τ : ℝ,
        (∑ j ∈ s, c j * ((1 + (a j : ℂ)) + (τ : ℂ) * Complex.I)⁻¹) *
          angularFourier (fun t : ℝ ↦ Complex.exp (t : ℂ) * φ t) (-τ) := by
  let F (t : ℝ) := ∑ j ∈ s, c j * causalDecay (1 + a j) t
  have hFi (j : J) (hj : j ∈ s) : Integrable (fun t ↦ c j * causalDecay (1 + a j) t) :=
    (causalDecay_integrable (by linarith [ha j hj])).const_mul (c j)
  have hF : Integrable F := integrable_finset_sum _ (fun j hj ↦ hFi j hj)
  have hFourier (τ : ℝ) :
      angularFourier F τ =
        ∑ j ∈ s, c j * ((1 + (a j : ℂ)) + (τ : ℂ) * Complex.I)⁻¹ := by
    rw [angularFourier_finsetSum s _ hFi]
    apply Finset.sum_congr rfl
    intro j hj
    rw [angularFourier_const_mul, angularFourier_causalDecay (by linarith [ha j hj]),
      Complex.ofReal_add, Complex.ofReal_one]
  have h := angularFourier_tested_inverse hF hφc hφ hφhat
  simp_rw [hFourier] at h
  refine (integral_congr_ae ?_).trans h
  filter_upwards with t
  have hd : F t = Complex.exp (-(t : ℂ)) * (∑ j ∈ s, c j * causalDecay (a j) t) := by
    simp only [F, ← damp_causalDecay, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hd]
  have he : Complex.exp (-(t : ℂ)) * Complex.exp (t : ℂ) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  calc
    _ = 1 * ((∑ j ∈ s, c j * causalDecay (a j) t) * φ t) := (one_mul _).symm
    _ = _ := by rw [← he]; ring

end PAM4D
