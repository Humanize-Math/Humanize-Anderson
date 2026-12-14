import PAM4D.AngularKernelLocalization
import PAM4D.TorusDysonInversionLine

/-! The Fourier coefficients of the time-cutoff literal torus
Dyson kernel are exactly the angular convolution used by the
physical H⁻⁷ residual estimate. -/

open Filter Function MeasureTheory Set VectorFourier
open scoped BigOperators ENNReal ContinuousMap FourierTransform InnerProductSpace

noncomputable section

namespace PAM4D

variable {L : ℝ} [Fact (0 < L)]
variable (U : C(PAMTorus L, ℂ)) {M : ℝ} (hM : 0 ≤ M) (hUM : ∀ x, ‖U x‖ ≤ M)
variable (hPos : ∀ u : torusFreeDomain L,
    0 ≤ (⟪(u : PhysicalTorusL2 L), compactTorusDysonShiftedGenerator U 0 u⟫_ℂ).re)

def compactTorusDysonDamped (t : ℝ) : PhysicalTorusOperator L :=
  (Ioi (0 : ℝ)).indicator (fun s => Complex.exp (-(s : ℂ)) •
    compactTorusDysonOperatorPositive U.continuous.measurable hM hUM s) t

theorem compactTorusDysonDamped_stronglyMeasurable : StronglyMeasurable (compactTorusDysonDamped U hM hUM) := by
  have hP : Continuous (fun s : ℝ => Complex.exp (-(s : ℂ))) :=
    Complex.continuous_exp.comp Complex.continuous_ofReal.neg
  exact (hP.stronglyMeasurable.smul
    (compactTorusDysonOperatorPositive_stronglyMeasurable U.continuous.measurable hM hUM)).indicator measurableSet_Ioi

include hPos in
theorem compactTorusDysonDamped_integrable : Integrable (compactTorusDysonDamped U hM hUM) := by
  have hOne : 0 < (1 : ℂ).re := by simp
  change Integrable ((Ioi (0 : ℝ)).indicator (fun s => Complex.exp (-(s : ℂ)) •
    compactTorusDysonOperatorPositive U.continuous.measurable hM hUM s))
  rw [integrable_indicator_iff measurableSet_Ioi]
  simpa only [neg_one_mul] using compactTorusDysonLaplace_integrable_of_positive U hM hUM hPos 1 hOne

theorem compactTorusDysonDamped_angularKernelFourier (τ : ℝ) :
    angularKernelFourier (compactTorusDysonDamped U hM hUM) τ =
      compactTorusDysonLaplace U hM hUM (1 + τ * Complex.I) := by
  let T (t : ℝ) := compactTorusDysonOperatorPositive U.continuous.measurable hM hUM t
  let m := (1 : ℂ) + τ * Complex.I
  change (∫ t : ℝ, Complex.exp ((-(τ*t) : ℝ) * Complex.I) •
    compactTorusDysonDamped U hM hUM t) = ∫ t : ℝ in Ioi 0, Complex.exp (-m*t) • T t
  rw [← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  exact .of_forall fun t => by
    change _ • (Ioi (0 : ℝ)).indicator (fun s => Complex.exp (-(s : ℂ)) • T s) t = _
    by_cases ht : t ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem ht, indicator_of_mem ht, smul_smul]
      have h : Complex.exp ((-(τ*t) : ℝ) * Complex.I) * Complex.exp (-(t : ℂ)) =
          Complex.exp (-m*t) := by
        rw [← Complex.exp_add]
        apply congrArg Complex.exp
        dsimp [m]
        push_cast
        ring
      rw [h]
    · rw [indicator_of_not_mem ht, indicator_of_not_mem ht, smul_zero]

theorem compactTorusDysonLaplace_line_stronglyMeasurable :
    StronglyMeasurable (fun τ : ℝ => compactTorusDysonLaplace U hM hUM (1 + τ * Complex.I)) := by
  simp_rw [← compactTorusDysonDamped_angularKernelFourier U hM hUM]
  exact angularKernelFourier_stronglyMeasurable (compactTorusDysonDamped_stronglyMeasurable U hM hUM)

private theorem angularKernelFourier_map {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace E] [CompleteSpace F]
    (J : E →L[ℂ] F) {U : ℝ → E} (hU : Integrable U) (τ : ℝ) :
    angularKernelFourier (fun t => J (U t)) τ = J (angularKernelFourier U τ) := by
  let p (t : ℝ) := Complex.exp ((-(τ*t) : ℝ) * Complex.I)
  have hp : Continuous p := by dsimp [p]; fun_prop
  have hi : Integrable (fun t => p t • U t) := Integrable.mono hU
    (hp.stronglyMeasurable.aestronglyMeasurable.smul hU.aestronglyMeasurable) (.of_forall fun t => by
      rw [norm_smul, show ‖p t‖ = 1 from Complex.norm_exp_ofReal_mul_I _, one_mul])
  have h := J.integral_comp_comm hi
  change (∫ t, p t • J (U t)) = J (∫ t, p t • U t)
  simpa only [map_smul] using h

include hPos in
theorem compactTorusDyson_localized_angularFourier (hL : 1 ≤ L)
    (χ : ℝ → ℂ) (hC : Continuous (fun t : ℝ => Complex.exp (t : ℂ) * χ t))
    (hI : Integrable (fun t : ℝ => Complex.exp (t : ℂ) * χ t))
    (hHat : Integrable (𝓕 (fun t : ℝ => Complex.exp (t : ℂ) * χ t))) (σ : ℝ) :
    angularKernelFourier (fun t => χ t • torusOperatorKernelH5 hL
      (compactTorusDysonOperatorPositive U.continuous.measurable hM hUM t)) σ =
      localizedAngularConvolution (angularFourier (fun t : ℝ => Complex.exp (t : ℂ) * χ t))
        (fun τ => torusOperatorKernelH5 hL (compactTorusDysonLaplace U hM hUM (1 + τ * Complex.I))) σ := by
  obtain ⟨C,hC₀,hBound⟩ := torusOperatorKernelH5_norm_le
  let J := (torusOperatorKernelH5Linear hL).mkContinuous (C * L^2) (hBound L hL)
  let F (t : ℝ) := J (compactTorusDysonDamped U hM hUM t)
  let φ (t : ℝ) := Complex.exp (t : ℂ) * χ t
  have hInt := compactTorusDysonDamped_integrable U hM hUM hPos
  have hFI : Integrable F := J.integrable_comp hInt
  have hTime : (fun t => χ t • torusOperatorKernelH5 hL
      (compactTorusDysonOperatorPositive U.continuous.measurable hM hUM t)) = fun t => φ t • F t := by
    funext t
    by_cases ht : t ∈ Ioi (0 : ℝ)
    · change χ t • J (compactTorusDysonOperatorPositive U.continuous.measurable hM hUM t) = _
      simp only [F, compactTorusDysonDamped, indicator_of_mem ht, map_smul, smul_smul, φ]
      have hm : (Complex.exp (t : ℂ) * χ t) * Complex.exp (-(t : ℂ)) = χ t := by
        rw [mul_right_comm, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
      rw [hm]
    · change χ t • J (compactTorusDysonOperatorPositive U.continuous.measurable hM hUM t) = _
      simp only [F, compactTorusDysonDamped, indicator_of_not_mem ht, compactTorusDysonOperatorPositive,
        dif_neg (show ¬ 0 < t from ht), map_zero, smul_zero]
  have hFreq (τ : ℝ) : angularKernelFourier F τ =
      torusOperatorKernelH5 hL (compactTorusDysonLaplace U hM hUM (1 + τ * Complex.I)) := by
    change angularKernelFourier (fun t => J (compactTorusDysonDamped U hM hUM t)) τ =
      J (compactTorusDysonLaplace U hM hUM (1 + τ * Complex.I))
    rw [angularKernelFourier_map J hInt, compactTorusDysonDamped_angularKernelFourier]
  rw [hTime, angularKernelFourier_smul_cutoff hFI hC hI hHat, funext hFreq]

end PAM4D
