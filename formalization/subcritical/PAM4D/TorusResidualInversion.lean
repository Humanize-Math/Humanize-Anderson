import PAM4D.TorusOperatorKernel
import PAM4D.LaplaceInversion
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Localized Fourier inversion of a physical torus residual

The spatial operator-to-kernel map is applied before temporal inversion.
Two negative temporal powers together with the spatial (H^{-5})
weight control the isotropic (H^{-7}) norm.
-/

open Filter MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform InnerProductSpace Topology

noncomputable section

namespace PAM4D

def angularTimeBracket (τ : ℝ) : ℝ := Real.sqrt (1 + τ ^ 2)

def angularTimeInvBracket (τ : ℝ) : ℝ := (angularTimeBracket τ)⁻¹

private theorem angularTimeBracket_pos (τ : ℝ) : 0 < angularTimeBracket τ := by
  unfold angularTimeBracket
  positivity

private theorem angularTimeInvBracket_nonneg (τ : ℝ) : 0 ≤ angularTimeInvBracket τ :=
  inv_nonneg.mpr (angularTimeBracket_pos τ).le

private theorem angularTimeInvBracket_sq (τ : ℝ) :
    angularTimeInvBracket τ ^ 2 = (1 + τ ^ 2)⁻¹ := by
  unfold angularTimeInvBracket angularTimeBracket
  rw [inv_pow, Real.sq_sqrt (by positivity)]

theorem angularTimeInvBracket_sq_integrable : Integrable (fun τ ↦ angularTimeInvBracket τ ^ 2) := by
  simp_rw [angularTimeInvBracket_sq]
  exact integrable_inv_one_add_sq

private theorem angularTimeBracket_triangle_bound (σ τ : ℝ) :
    angularTimeBracket τ ≤ 2 * angularTimeBracket σ * angularTimeBracket (σ - τ) := by
  have hg : 1 + τ ^ 2 ≤ 4 * (1 + σ ^ 2) * (1 + (σ - τ) ^ 2) := by
    nlinarith only [sq_nonneg (σ + (σ - τ)), sq_nonneg σ, sq_nonneg (σ - τ),
      mul_nonneg (sq_nonneg σ) (sq_nonneg (σ - τ))]
  calc
    _ ≤ Real.sqrt (4 * (1 + σ ^ 2) * (1 + (σ - τ) ^ 2)) := Real.sqrt_le_sqrt hg
    _ = _ := by
      rw [Real.sqrt_mul (by positivity : 0 ≤ 4 * (1 + σ ^ 2)),
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
      rw [show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      rfl

private theorem angularTimeShift_le {a : ℝ → ℂ} {A : ℝ}
    (hA : ∀ τ, angularTimeBracket τ * ‖a τ‖ ≤ A) (σ τ : ℝ) :
    ‖a (σ - τ)‖ ≤ 2 * A * angularTimeBracket σ * angularTimeInvBracket τ := by
  have ht := angularTimeBracket_pos τ
  unfold angularTimeInvBracket
  rw [← div_eq_mul_inv, le_div_iff₀ ht]
  calc
    _ ≤ ‖a (σ - τ)‖ * (2 * angularTimeBracket σ * angularTimeBracket (σ - τ)) :=
      mul_le_mul_of_nonneg_left (angularTimeBracket_triangle_bound σ τ) (norm_nonneg _)
    _ = (2 * angularTimeBracket σ) * (angularTimeBracket (σ - τ) * ‖a (σ - τ)‖) := by ring
    _ ≤ (2 * angularTimeBracket σ) * A :=
      mul_le_mul_of_nonneg_left (hA _) (mul_nonneg (by norm_num) (angularTimeBracket_pos σ).le)
    _ = _ := by ring

section CutoffConvolution

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- Localizing the inverse transform in time acts by convolution in angular
frequency. The numerical factor is the angular inversion normalization. -/
def localizedAngularConvolution (a : ℝ → ℂ) (F : ℝ → H) (σ : ℝ) : H :=
  ((2 * Real.pi)⁻¹ : ℂ) • ∫ τ, a (σ - τ) • F τ

theorem localizedAngularConvolution_stronglyMeasurable {a : ℝ → ℂ} {F : ℝ → H}
    (ha : StronglyMeasurable a) (hF : StronglyMeasurable F) :
    StronglyMeasurable (localizedAngularConvolution a F) := by
  have hsub : Measurable (fun z : ℝ × ℝ ↦ z.1 - z.2) := measurable_fst.sub measurable_snd
  have hm : StronglyMeasurable (fun z : ℝ × ℝ ↦ a (z.1 - z.2) • F z.2) :=
    (ha.comp_measurable hsub).smul (hF.comp_measurable measurable_snd)
  exact (hm.integral_prod_right' (ν := (volume : Measure ℝ))).const_smul _

theorem localizedAngularConvolution_integrable_section {a : ℝ → ℂ} {F : ℝ → H} {A : ℝ}
    (ha : StronglyMeasurable a) (hF : StronglyMeasurable F)
    (hA : ∀ τ, angularTimeBracket τ * ‖a τ‖ ≤ A)
    (hG : Integrable (fun τ ↦ angularTimeInvBracket τ * ‖F τ‖)) (σ : ℝ) :
    Integrable (fun τ ↦ a (σ - τ) • F τ) := by
  refine (hG.const_mul (2 * A * angularTimeBracket σ)).mono'
    ((ha.comp_measurable (measurable_const.sub measurable_id)).smul hF).aestronglyMeasurable ?_
  filter_upwards with τ
  rw [norm_smul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (angularTimeShift_le hA σ τ) (norm_nonneg _)

theorem localizedAngularConvolution_norm_le {a : ℝ → ℂ} {F : ℝ → H} {A : ℝ}
    (hA : ∀ τ, angularTimeBracket τ * ‖a τ‖ ≤ A)
    (hG : Integrable (fun τ ↦ angularTimeInvBracket τ * ‖F τ‖)) (σ : ℝ) :
    ‖localizedAngularConvolution a F σ‖ ≤
      (2 * Real.pi)⁻¹ * (2 * A) * (∫ τ, angularTimeInvBracket τ * ‖F τ‖) * angularTimeBracket σ := by
  have hbound := norm_integral_le_of_norm_le
    (f := fun τ ↦ a (σ - τ) • F τ) (hG.const_mul (2 * A * angularTimeBracket σ))
    (Eventually.of_forall fun τ ↦ by
      rw [norm_smul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (angularTimeShift_le hA σ τ) (norm_nonneg _))
  rw [integral_const_mul] at hbound
  have hcast : ((2 : ℂ) * (Real.pi : ℂ))⁻¹ = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) := by norm_cast
  rw [localizedAngularConvolution, norm_smul, hcast, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left hbound (by positivity)).trans_eq (by ring)

private def residualAngularPhase (τ t : ℝ) : ℂ :=
  Complex.exp ((-(τ * t) : ℝ) * Complex.I)

private theorem residualAngularPhase_norm (τ t : ℝ) :
    ‖residualAngularPhase τ t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

private theorem residualAngularPhase_shift (σ τ t : ℝ) :
    residualAngularPhase σ t * residualAngularPhase (-τ) t = residualAngularPhase (σ - τ) t := by
  unfold residualAngularPhase
  rw [← Complex.exp_add]
  push_cast
  congr 1
  ring

/-- Inverse angular transform before applying a time test. The Bochner
integral applies in particular to every integrable frequency truncation. -/
def inverseAngularKernel (F : ℝ → H) (t : ℝ) : H :=
  ((2 * Real.pi)⁻¹ : ℂ) • ∫ τ, residualAngularPhase (-τ) t • F τ

/-- Fourier transform of a Hilbert-valued temporal kernel. -/
def angularKernelFourier (U : ℝ → H) (σ : ℝ) : H :=
  ∫ t, residualAngularPhase σ t • U t

/-- The Fourier transform of the actual time-localized inverse kernel is
the normalized angular convolution. For a parabolic cutoff the multiplier
`ψ` is `χ(t) e^t`. -/
theorem angularKernelFourier_localizedInverse [CompleteSpace H] {F : ℝ → H} {ψ : ℝ → ℂ}
    (hF : Integrable F) (hψ : Integrable ψ) (σ : ℝ) :
    angularKernelFourier (fun t ↦ ψ t • inverseAngularKernel F t) σ =
      localizedAngularConvolution (angularFourier ψ) F σ := by
  let c : ℂ := (2 * Real.pi)⁻¹
  let G (t τ : ℝ) := (residualAngularPhase σ t * ψ t * residualAngularPhase (-τ) t) • F τ
  have hσ : Continuous (residualAngularPhase σ) := by unfold residualAngularPhase; fun_prop
  have hτ : Continuous (fun z : ℝ × ℝ ↦ residualAngularPhase (-z.2) z.1) := by
    unfold residualAngularPhase
    fun_prop
  have hG : Integrable (fun z : ℝ × ℝ ↦ G z.1 z.2)
      ((volume : Measure ℝ).prod volume) := by
    refine (hψ.norm.mul_prod hF.norm).mono'
      ((((hσ.comp continuous_fst).aestronglyMeasurable.mul hψ.aestronglyMeasurable.fst).mul
        hτ.aestronglyMeasurable).smul hF.aestronglyMeasurable.snd) ?_
    filter_upwards with z
    simp only [G, norm_smul, norm_mul, residualAngularPhase_norm, one_mul, mul_one, le_rfl]
  have houter (t : ℝ) :
      residualAngularPhase σ t • (ψ t • inverseAngularKernel F t) = c • ∫ τ, G t τ := by
    change residualAngularPhase σ t •
        (ψ t • (c • ∫ τ, residualAngularPhase (-τ) t • F τ)) = _
    calc
      _ = c • ((residualAngularPhase σ t * ψ t) • ∫ τ, residualAngularPhase (-τ) t • F τ) := by
        simp only [← mul_smul]
        congr 1
        ring
      _ = _ := by
        rw [← integral_smul]
        simp only [G, mul_smul]
  have hinner (τ : ℝ) : (∫ t, G t τ) = angularFourier ψ (σ - τ) • F τ := by
    rw [angularFourier_integral, ← integral_smul_const]
    apply integral_congr_ae
    filter_upwards with t
    change (residualAngularPhase σ t * ψ t * residualAngularPhase (-τ) t) • F τ =
      (residualAngularPhase (σ - τ) t * ψ t) • F τ
    rw [mul_right_comm, residualAngularPhase_shift]
  unfold angularKernelFourier localizedAngularConvolution
  simp_rw [houter, integral_smul]
  rw [integral_integral_swap hG]
  simp_rw [hinner]
  rfl

/-- The same identity with an explicit symmetric frequency cutoff. -/
theorem angularKernelFourier_localizedInverse_truncate [CompleteSpace H]
    {F : ℝ → H} {ψ : ℝ → ℂ} (R : ℝ) (hF : IntegrableOn F (Icc (-R) R))
    (hψ : Integrable ψ) (σ : ℝ) :
    angularKernelFourier
      (fun t ↦ ψ t • inverseAngularKernel ((Icc (-R) R).indicator F) t) σ =
      ((2 * Real.pi)⁻¹ : ℂ) • ∫ τ in Icc (-R) R, angularFourier ψ (σ - τ) • F τ := by
  rw [angularKernelFourier_localizedInverse ((integrable_indicator_iff measurableSet_Icc).mpr hF) hψ,
    localizedAngularConvolution, ← integral_indicator measurableSet_Icc]
  congr 1
  apply integral_congr_ae
  filter_upwards with τ
  by_cases hτ : τ ∈ Icc (-R) R <;> simp [hτ]

end CutoffConvolution

private theorem angularFourier_norm_le_integral_norm (f : ℝ → ℂ) (τ : ℝ) :
    ‖angularFourier f τ‖ ≤ ∫ t, ‖f t‖ := by
  rw [angularFourier_integral]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  apply integral_congr_ae
  filter_upwards with t
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- A compactly supported time multiplier has the weighted Fourier
supremum required by the localized inversion estimate. -/
theorem angularFourier_timeCutoff_bound {ψ : ℝ → ℂ} (hψ : ContDiff ℝ 1 ψ)
    (hs : HasCompactSupport ψ) :
    ∃ A : ℝ, 0 ≤ A ∧ Integrable ψ ∧ StronglyMeasurable (angularFourier ψ) ∧
      ∀ τ, angularTimeBracket τ * ‖angularFourier ψ τ‖ ≤ A := by
  have hi : Integrable ψ := hψ.continuous.integrable_of_hasCompactSupport hs
  have hid : Integrable (deriv ψ) := (hψ.continuous_deriv le_rfl).integrable_of_hasCompactSupport hs.deriv
  have hfc : Continuous (angularFourier ψ) := by
    unfold angularFourier
    exact (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hi).comp
      (continuous_id.div_const _)
  let A₀ := ∫ t, ‖ψ t‖
  let A₁ := ∫ t, ‖deriv ψ t‖
  refine ⟨A₀ + A₁, add_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)
    (integral_nonneg fun _ ↦ norm_nonneg _), hi, hfc.stronglyMeasurable, ?_⟩
  intro τ
  have hder : angularFourier (deriv ψ) τ =
      (τ : ℂ) * Complex.I * angularFourier ψ τ := by
    have h := congrFun (Real.fourierIntegral_deriv hi (hψ.differentiable (by norm_num)) hid)
      (τ / (2 * Real.pi))
    unfold angularFourier
    rw [h, smul_eq_mul]
    congr 1
    push_cast
    field_simp [Real.pi_ne_zero]
    ring
  have h₀ : ‖angularFourier ψ τ‖ ≤ A₀ := angularFourier_norm_le_integral_norm ψ τ
  have h₁ : |τ| * ‖angularFourier ψ τ‖ ≤ A₁ := by
    have hh := angularFourier_norm_le_integral_norm (deriv ψ) τ
    simpa only [hder, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs] using hh
  have hb : angularTimeBracket τ ≤ 1 + |τ| := by
    unfold angularTimeBracket
    refine (Real.sqrt_le_iff).mpr ⟨by positivity, ?_⟩
    nlinarith only [abs_nonneg τ, sq_abs τ]
  calc
    _ ≤ (1 + |τ|) * ‖angularFourier ψ τ‖ := mul_le_mul_of_nonneg_right hb (norm_nonneg _)
    _ ≤ _ := by rw [add_mul, one_mul]; exact add_le_add h₀ h₁

/-- The multiplier `χ(t)e^t` from the real-part-one Laplace line. -/
theorem angularFourier_laplaceTimeCutoff_bound {χ : ℝ → ℂ} (hχ : ContDiff ℝ 1 χ)
    (hs : HasCompactSupport χ) :
    ∃ A : ℝ, 0 ≤ A ∧ Integrable (fun t : ℝ ↦ χ t * Complex.exp (t : ℂ)) ∧
      StronglyMeasurable (angularFourier (fun t : ℝ ↦ χ t * Complex.exp (t : ℂ))) ∧
      ∀ τ, angularTimeBracket τ * ‖angularFourier (fun t : ℝ ↦ χ t * Complex.exp (t : ℂ)) τ‖ ≤ A := by
  have hexp : ContDiff ℝ 1 (fun t : ℝ ↦ Complex.exp (t : ℂ)) :=
    Complex.contDiff_exp.comp Complex.ofRealCLM.contDiff
  exact angularFourier_timeCutoff_bound (hχ.mul hexp) hs.mul_right

abbrev TorusResidualFrequency := ℝ × (Grid 4 × Grid 4)

def torusResidualFrequencyMeasure : Measure TorusResidualFrequency :=
  (volume : Measure ℝ).prod Measure.count

private def torusResidualSpatialBase (L : ℝ) (kl : Grid 4 × Grid 4) : ℝ :=
  1 + (∑ j : Fin 4, (gridPoint (2 * Real.pi / L) kl.1 j) ^ 2) +
    ∑ j : Fin 4, (gridPoint (2 * Real.pi / L) kl.2 j) ^ 2

private theorem torusResidualSpatialBase_one_le (L : ℝ) (kl : Grid 4 × Grid 4) :
    1 ≤ torusResidualSpatialBase L kl := by
  have h₁ : 0 ≤ ∑ j : Fin 4, (gridPoint (2 * Real.pi / L) kl.1 j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h₂ : 0 ≤ ∑ j : Fin 4, (gridPoint (2 * Real.pi / L) kl.2 j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  unfold torusResidualSpatialBase
  linarith

def torusResidualH7toH5Weight (L : ℝ) (z : TorusResidualFrequency) : ℝ :=
  (torusResidualSpatialBase L z.2 + z.1 ^ 2) ^ (-7 : ℝ) /
    (torusResidualSpatialBase L z.2) ^ (-5 : ℝ)

theorem torusResidualH7toH5Weight_nonneg (L : ℝ) (z : TorusResidualFrequency) :
    0 ≤ torusResidualH7toH5Weight L z := by
  have hp := (zero_le_one : (0 : ℝ) ≤ 1).trans (torusResidualSpatialBase_one_le L z.2)
  exact div_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hp _)

theorem torusResidualH7toH5Weight_le (L : ℝ) (z : TorusResidualFrequency) :
    torusResidualH7toH5Weight L z ≤ angularTimeInvBracket z.1 ^ 4 := by
  let b := torusResidualSpatialBase L z.2
  have hb : 1 ≤ b := torusResidualSpatialBase_one_le L z.2
  have hb₀ : 0 < b := zero_lt_one.trans_le hb
  have hs : 0 < b + z.1 ^ 2 := by positivity
  change (b + z.1 ^ 2) ^ (-7 : ℝ) / b ^ (-5 : ℝ) ≤ _
  rw [div_le_iff₀ (Real.rpow_pos_of_pos hb₀ _)]
  have hweight : angularTimeInvBracket z.1 ^ 4 = (1 + z.1 ^ 2) ^ (-2 : ℝ) := by
    calc
      _ = (angularTimeInvBracket z.1 ^ 2) ^ 2 := by ring
      _ = _ := by rw [angularTimeInvBracket_sq, Real.rpow_neg (by positivity), Real.rpow_two, inv_pow]
  rw [hweight, show (-7 : ℝ) = -2 + -5 by norm_num, Real.rpow_add hs]
  exact mul_le_mul
    (Real.rpow_le_rpow_of_nonpos (by positivity) (add_le_add_right hb _) (by norm_num))
    (Real.rpow_le_rpow_of_nonpos hb₀ (le_add_of_nonneg_right (sq_nonneg _)) (by norm_num))
    (Real.rpow_nonneg hs.le _) (Real.rpow_nonneg (by positivity) _)

/-- Continuously indexed temporal Fourier coefficient, already multiplied
by the square-root of the full isotropic (H^{-7}) weight. -/
def torusLocalizedResidualH7Coord (L : ℝ) (a : ℝ → ℂ) (F : ℝ → TorusOperatorH5)
    (z : TorusResidualFrequency) : ℂ :=
  (Real.sqrt (torusResidualH7toH5Weight L z) : ℂ) * localizedAngularConvolution a F z.1 z.2

private theorem torusOperatorH5_continuous_eval (kl : Grid 4 × Grid 4) :
    Continuous (fun f : TorusOperatorH5 ↦ f kl) := by
  have hl : LipschitzWith 1 (fun f : TorusOperatorH5 ↦ f kl) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro f g
    simpa only [dist_eq_norm, NNReal.coe_one, one_mul, lp.coeFn_sub, Pi.sub_apply] using
      lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (f - g) kl
  exact hl.continuous

theorem torusLocalizedResidualH7Coord_measurable (L : ℝ)
    {a : ℝ → ℂ} {F : ℝ → TorusOperatorH5} (ha : StronglyMeasurable a) (hF : StronglyMeasurable F) :
    Measurable (torusLocalizedResidualH7Coord L a F) := by
  apply measurable_from_prod_countable
  intro kl
  have hw : Measurable (fun σ : ℝ ↦
      (Real.sqrt (torusResidualH7toH5Weight L (σ, kl)) : ℂ)) := by
    unfold torusResidualH7toH5Weight
    fun_prop
  exact hw.mul (((torusOperatorH5_continuous_eval kl).comp_stronglyMeasurable
    (localizedAngularConvolution_stronglyMeasurable ha hF)).measurable)

theorem torusLocalizedResidualH7Coord_lintegral_spatial (L σ : ℝ)
    (a : ℝ → ℂ) (F : ℝ → TorusOperatorH5) :
    (∫⁻ kl : Grid 4 × Grid 4, ENNReal.ofReal (‖torusLocalizedResidualH7Coord L a F (σ, kl)‖ ^ 2)
        ∂Measure.count) ≤
      ENNReal.ofReal (angularTimeInvBracket σ ^ 4 * ‖localizedAngularConvolution a F σ‖ ^ 2) := by
  let u := localizedAngularConvolution a F σ
  have hr : 0 ≤ angularTimeInvBracket σ ^ 4 := pow_nonneg (angularTimeInvBracket_nonneg _) _
  rw [lintegral_count, ENNReal.ofReal_mul hr]
  calc
    _ ≤ ∑' kl : Grid 4 × Grid 4, ENNReal.ofReal (angularTimeInvBracket σ ^ 4) *
        ENNReal.ofReal (‖u kl‖ ^ 2) := by
      apply ENNReal.tsum_le_tsum
      intro kl
      rw [torusLocalizedResidualH7Coord, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt (torusResidualH7toH5Weight_nonneg _ _), ← ENNReal.ofReal_mul hr]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (torusResidualH7toH5Weight_le L (σ, kl)) (sq_nonneg _))
    _ = _ := by
      have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
      have hs : Summable (fun kl ↦ ‖u kl‖ ^ 2) := by
        simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using (memℓp_gen_iff hp).mp (lp.memℓp u)
      have hn : ‖u‖ ^ 2 = ∑' kl, ‖u kl‖ ^ 2 := by
        simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using lp.norm_rpow_eq_tsum hp u
      rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hs, ← hn]

/-- The isotropic Fourier energy after localization is controlled by one
weighted temporal integral of the spatial (H^{-5}) family. -/
theorem torusLocalizedResidualH7_energy (L : ℝ)
    {a : ℝ → ℂ} {F : ℝ → TorusOperatorH5} {A : ℝ}
    (ha : StronglyMeasurable a) (hF : StronglyMeasurable F) (hA₀ : 0 ≤ A)
    (hA : ∀ τ, angularTimeBracket τ * ‖a τ‖ ≤ A)
    (hG : Integrable (fun τ ↦ angularTimeInvBracket τ * ‖F τ‖)) :
    (∫⁻ z, ENNReal.ofReal (‖torusLocalizedResidualH7Coord L a F z‖ ^ 2)
        ∂torusResidualFrequencyMeasure) ≤
      ENNReal.ofReal (((2 * Real.pi)⁻¹ * (2 * A) *
        (∫ τ, angularTimeInvBracket τ * ‖F τ‖)) ^ 2) *
        ENNReal.ofReal (∫ τ, angularTimeInvBracket τ ^ 2) := by
  let M := (2 * Real.pi)⁻¹ * (2 * A) * (∫ τ, angularTimeInvBracket τ * ‖F τ‖)
  have hM : 0 ≤ M := mul_nonneg (by positivity)
    (integral_nonneg fun τ ↦ mul_nonneg (angularTimeInvBracket_nonneg _) (norm_nonneg _))
  have hm := (((torusLocalizedResidualH7Coord_measurable L ha hF).norm).pow_const 2).ennreal_ofReal
  unfold torusResidualFrequencyMeasure
  rw [lintegral_prod _ hm.aemeasurable]
  calc
    _ ≤ ∫⁻ σ, ENNReal.ofReal (M ^ 2) * ENNReal.ofReal (angularTimeInvBracket σ ^ 2) := by
      apply lintegral_mono
      intro σ
      refine (torusLocalizedResidualH7Coord_lintegral_spatial L σ a F).trans ?_
      change _ ≤ ENNReal.ofReal (M ^ 2) * ENNReal.ofReal (angularTimeInvBracket σ ^ 2)
      rw [← ENNReal.ofReal_mul (sq_nonneg M)]
      apply ENNReal.ofReal_le_ofReal
      refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
        (localizedAngularConvolution_norm_le hA hG σ) 2)
          (pow_nonneg (angularTimeInvBracket_nonneg _) 4)).trans_eq ?_
      have he : angularTimeInvBracket σ * angularTimeBracket σ = 1 :=
        inv_mul_cancel₀ (angularTimeBracket_pos σ).ne'
      calc
        _ = M ^ 2 * angularTimeInvBracket σ ^ 2 *
            (angularTimeInvBracket σ * angularTimeBracket σ) ^ 2 := by dsimp [M]; ring
        _ = _ := by rw [he, one_pow, mul_one]
    _ = _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← ofReal_integral_eq_lintegral_ofReal angularTimeInvBracket_sq_integrable
          (Eventually.of_forall fun _ ↦ sq_nonneg _)]

theorem torusLocalizedResidualH7_memLp (L : ℝ)
    {a : ℝ → ℂ} {F : ℝ → TorusOperatorH5} {A : ℝ}
    (ha : StronglyMeasurable a) (hF : StronglyMeasurable F) (hA₀ : 0 ≤ A)
    (hA : ∀ τ, angularTimeBracket τ * ‖a τ‖ ≤ A)
    (hG : Integrable (fun τ ↦ angularTimeInvBracket τ * ‖F τ‖)) :
    MemLp (torusLocalizedResidualH7Coord L a F) 2 torusResidualFrequencyMeasure := by
  have hm := torusLocalizedResidualH7Coord_measurable L ha hF
  apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
  refine ⟨(hm.norm.pow_const 2).aestronglyMeasurable, ?_⟩
  simp only [HasFiniteIntegral, Real.enorm_of_nonneg (sq_nonneg _)]
  exact (torusLocalizedResidualH7_energy L ha hF hA₀ hA hG).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)

/-- Temporal inversion of the resolvent residual after applying the
physical torus (H^{-5}) kernel map. The two factors of the inverse
temporal bracket come from the localized Fourier bound and the resolvent
norm on the inversion line. -/
theorem torusOperatorLocalizedResidualH7_energy :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℝ) [Fact (0 < L)] (hL : 1 ≤ L)
      (J R T : ℝ → (PhysicalTorusL2 L →L[ℂ] PhysicalTorusL2 L)) {a : ℝ → ℂ} {A : ℝ},
      StronglyMeasurable a → StronglyMeasurable J →
      0 ≤ A → (∀ τ, angularTimeBracket τ * ‖a τ‖ ≤ A) →
      (∀ τ, J τ = -((R τ).comp (T τ))) →
      (∀ τ, ‖R τ‖ ≤ angularTimeInvBracket τ) →
      Integrable (fun τ ↦ angularTimeInvBracket τ ^ 2 * ‖T τ‖) →
      (∫⁻ z, ENNReal.ofReal
        (‖torusLocalizedResidualH7Coord L a (fun τ ↦ torusOperatorKernelH5 hL (J τ)) z‖ ^ 2)
          ∂torusResidualFrequencyMeasure) ≤
        ENNReal.ofReal (((2 * Real.pi)⁻¹ * (2 * A) * (C * L ^ 2) *
          (∫ τ, angularTimeInvBracket τ ^ 2 * ‖T τ‖)) ^ 2) *
          ENNReal.ofReal (∫ τ, angularTimeInvBracket τ ^ 2) := by
  obtain ⟨C, hC, hK⟩ := torusOperatorKernelH5_norm_le
  refine ⟨C, hC, ?_⟩
  intro L hL₀ hL J R T a A ha hJ hA₀ hA hres hR hTI
  let F (τ : ℝ) := torusOperatorKernelH5 hL (J τ)
  have hF : StronglyMeasurable F := (continuous_torusOperatorKernelH5 hL).comp_stronglyMeasurable hJ
  have hGm : StronglyMeasurable (fun τ ↦ angularTimeInvBracket τ * ‖F τ‖) := by
    have ht : Continuous angularTimeInvBracket := by
      unfold angularTimeInvBracket angularTimeBracket
      exact (continuous_const.add (continuous_id.pow 2)).sqrt.inv₀
        (fun τ ↦ (angularTimeBracket_pos τ).ne')
    exact ht.stronglyMeasurable.mul hF.norm
  have hG (τ : ℝ) : angularTimeInvBracket τ * ‖F τ‖ ≤
      (C * L ^ 2) * (angularTimeInvBracket τ ^ 2 * ‖T τ‖) := by
    have hJ' : ‖J τ‖ ≤ angularTimeInvBracket τ * ‖T τ‖ := by
      rw [hres, norm_neg]
      exact ((R τ).opNorm_comp_le (T τ)).trans
        (mul_le_mul_of_nonneg_right (hR τ) (norm_nonneg _))
    have hC' : 0 ≤ C * L ^ 2 := mul_nonneg hC (sq_nonneg _)
    calc
      _ ≤ angularTimeInvBracket τ * ((C * L ^ 2) * (angularTimeInvBracket τ * ‖T τ‖)) :=
        mul_le_mul_of_nonneg_left ((hK L hL (J τ)).trans (mul_le_mul_of_nonneg_left hJ' hC'))
          (angularTimeInvBracket_nonneg τ)
      _ = _ := by ring
  have hGI : Integrable (fun τ ↦ angularTimeInvBracket τ * ‖F τ‖) :=
    (hTI.const_mul (C * L ^ 2)).mono' hGm.aestronglyMeasurable
      (Eventually.of_forall fun τ ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (angularTimeInvBracket_nonneg _) (norm_nonneg _))]
        exact hG τ)
  have hGbound : (∫ τ, angularTimeInvBracket τ * ‖F τ‖) ≤
      (C * L ^ 2) * ∫ τ, angularTimeInvBracket τ ^ 2 * ‖T τ‖ := by
    rw [← integral_const_mul]
    exact integral_mono hGI (hTI.const_mul (C * L ^ 2)) hG
  refine (torusLocalizedResidualH7_energy L ha hF hA₀ hA hGI).trans ?_
  apply mul_le_mul' _ le_rfl
  apply ENNReal.ofReal_le_ofReal
  rw [mul_assoc ((2 * Real.pi)⁻¹ * (2 * A))]
  refine pow_le_pow_left₀ (mul_nonneg (by positivity) ?_)
    (mul_le_mul_of_nonneg_left hGbound (by positivity)) 2
  exact integral_nonneg fun τ ↦ mul_nonneg (angularTimeInvBracket_nonneg _) (norm_nonneg _)

private theorem integrable_indicator_invBracket_norm {F : ℝ → TorusOperatorH5} {K : Set ℝ}
    (hK : MeasurableSet K) (hG : Integrable (fun τ ↦ angularTimeInvBracket τ * ‖F τ‖)) :
    Integrable (fun τ ↦ angularTimeInvBracket τ * ‖K.indicator F τ‖) := by
  have he (τ : ℝ) : angularTimeInvBracket τ * ‖K.indicator F τ‖ =
      K.indicator (fun τ ↦ angularTimeInvBracket τ * ‖F τ‖) τ := by
    by_cases hτ : τ ∈ K <;> simp [hτ]
  simpa only [he] using hG.indicator hK

private theorem localizedAngularConvolution_indicator_split
    {a : ℝ → ℂ} {F : ℝ → TorusOperatorH5} {K : Set ℝ} {A : ℝ}
    (hK : MeasurableSet K) (ha : StronglyMeasurable a) (hF : StronglyMeasurable F)
    (hA : ∀ τ, angularTimeBracket τ * ‖a τ‖ ≤ A)
    (hG : Integrable (fun τ ↦ angularTimeInvBracket τ * ‖F τ‖)) (σ : ℝ) :
    localizedAngularConvolution a F σ =
      localizedAngularConvolution a (K.indicator F) σ +
        localizedAngularConvolution a (Kᶜ.indicator F) σ := by
  have hi := localizedAngularConvolution_integrable_section ha (hF.indicator hK) hA
    (integrable_indicator_invBracket_norm hK hG) σ
  have hc := localizedAngularConvolution_integrable_section ha (hF.indicator hK.compl) hA
    (integrable_indicator_invBracket_norm hK.compl hG) σ
  rw [localizedAngularConvolution, localizedAngularConvolution, localizedAngularConvolution,
    ← smul_add, ← integral_add hi hc]
  congr 1
  apply integral_congr_ae
  filter_upwards with τ
  by_cases hτ : τ ∈ K <;> simp [hτ]

/-- Removal of the symmetric temporal frequency cutoff in the actual
isotropic (H^{-7}) Fourier energy. -/
theorem torusLocalizedResidualH7_truncate_tendsto (L : ℝ)
    {a : ℝ → ℂ} {F : ℝ → TorusOperatorH5} {A : ℝ}
    (ha : StronglyMeasurable a) (hF : StronglyMeasurable F) (hA₀ : 0 ≤ A)
    (hA : ∀ τ, angularTimeBracket τ * ‖a τ‖ ≤ A)
    (hG : Integrable (fun τ ↦ angularTimeInvBracket τ * ‖F τ‖)) :
    Tendsto (fun n : ℕ ↦ ∫⁻ z,
      ENNReal.ofReal (‖torusLocalizedResidualH7Coord L a F z -
        torusLocalizedResidualH7Coord L a ((Icc (-(n : ℝ)) n).indicator F) z‖ ^ 2)
        ∂torusResidualFrequencyMeasure) atTop (𝓝 0) := by
  let K (n : ℕ) := Icc (-(n : ℝ)) n
  have hK (n : ℕ) : MeasurableSet (K n) := measurableSet_Icc
  have hKm : Antitone (fun n ↦ (K n)ᶜ) := by
    intro m n hmn
    have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
    exact compl_subset_compl.mpr (Icc_subset_Icc (neg_le_neg hmn') hmn')
  have hcover : ⋃ n, K n = univ := eq_univ_of_forall (fun t ↦ by
    obtain ⟨n, hn⟩ := exists_nat_ge |t|
    exact mem_iUnion.mpr ⟨n, abs_le.mp hn⟩)
  have hKnull : (⋂ n, (K n)ᶜ) = ∅ := by rw [← compl_iUnion, hcover, compl_univ]
  let G (τ : ℝ) := angularTimeInvBracket τ * ‖F τ‖
  have hi := hKm.tendsto_setIntegral (fun n ↦ (hK n).compl) (f := G) hG.integrableOn
  rw [hKnull, setIntegral_empty] at hi
  have htail (n : ℕ) : (∫ τ, angularTimeInvBracket τ * ‖(K n)ᶜ.indicator F τ‖) =
      ∫ τ in (K n)ᶜ, G τ := by
    rw [← integral_indicator (hK n).compl]
    apply integral_congr_ae
    filter_upwards with τ
    by_cases hτ : τ ∈ K n <;> simp [G, hτ]
  let C := (2 * Real.pi)⁻¹ * (2 * A)
  have hlim : Tendsto (fun n ↦
      ENNReal.ofReal ((C * ∫ τ in (K n)ᶜ, G τ) ^ 2) *
        ENNReal.ofReal (∫ τ, angularTimeInvBracket τ ^ 2))
      atTop (𝓝 0) := by
    simpa only [mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), ENNReal.ofReal_zero, zero_mul] using
      ENNReal.Tendsto.mul_const
        (b := ENNReal.ofReal (∫ τ, angularTimeInvBracket τ ^ 2))
        (ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((hi.const_mul C).pow 2))
        (Or.inr ENNReal.ofReal_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ ↦ zero_le _) (fun n ↦ ?_)
  have he (z : TorusResidualFrequency) :
      torusLocalizedResidualH7Coord L a F z -
          torusLocalizedResidualH7Coord L a ((K n).indicator F) z =
        torusLocalizedResidualH7Coord L a ((K n)ᶜ.indicator F) z := by
    unfold torusLocalizedResidualH7Coord
    rw [localizedAngularConvolution_indicator_split (hK n) ha hF hA hG,
      lp.coeFn_add, Pi.add_apply, mul_add, add_sub_cancel_left]
  change (∫⁻ z, ENNReal.ofReal
    (‖torusLocalizedResidualH7Coord L a F z -
      torusLocalizedResidualH7Coord L a ((K n).indicator F) z‖ ^ 2) ∂torusResidualFrequencyMeasure) ≤ _
  simp_rw [he]
  have hb := torusLocalizedResidualH7_energy L ha (hF.indicator (hK n).compl) hA₀ hA
    (integrable_indicator_invBracket_norm (hK n).compl hG)
  rwa [htail] at hb

end PAM4D
