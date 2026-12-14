import PAM4D.TorusDysonLocalizedFourier
import PAM4D.SmoothCutoffFourier
import PAM4D.TorusResidualProbability

/-! The isotropic H⁻⁷ residual bound applies to the actual Fourier
transform of the compact time-cutoff Dyson kernel. -/

open Filter Function MeasureTheory Set VectorFourier
open scoped BigOperators ENNReal ContinuousMap FourierTransform InnerProductSpace

noncomputable section

namespace PAM4D

variable {L : ℝ} [Fact (0 < L)]

def compactTorusDysonLocalizedH7Coord (hL : 1 ≤ L) (U : C(PAMTorus L, ℂ)) {M : ℝ}
    (hM : 0 ≤ M) (hUM : ∀ x, ‖U x‖ ≤ M) (χ : ℝ → ℂ) (z : TorusResidualFrequency) : ℂ :=
  (Real.sqrt (torusResidualH7toH5Weight L z) : ℂ) *
    angularKernelFourier (fun t => χ t • torusOperatorKernelH5 hL
      (compactTorusDysonOperatorPositive U.continuous.measurable hM hUM t)) z.1 z.2

private theorem angularTimeInvBracket_sq_integrable' :
    Integrable (fun τ => angularTimeInvBracket τ ^ 2) := by
  have hEq (τ : ℝ) : angularTimeInvBracket τ ^ 2 = (1 + τ ^ 2)⁻¹ := by
    rw [angularTimeInvBracket, angularTimeBracket, inv_pow, Real.sq_sqrt (by positivity)]
  simpa only [hEq] using integrable_inv_one_add_sq

set_option maxHeartbeats 850000 in
/-- The literal cutoff kernel minus the localized numerical
parametrix is an actual weighted H⁻⁷ element, with the same bound as
the inversion-line residual. -/
theorem compactTorusDysonLocalizedH7_residual_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L : ℝ} [Fact (0 < L)] (hL : 1 ≤ L) (χ : ℝ → ℂ)
      (_hχ : ContDiff ℝ 2 χ) (_hSupp : HasCompactSupport χ),
      ∃ A : ℝ, 0 ≤ A ∧ ∀ (U : C(PAMTorus L, ℂ)) {M : ℝ}
        (hM : 0 ≤ M) (hUM : ∀ x, ‖U x‖ ≤ M),
        (∀ u : torusFreeDomain L,
          0 ≤ (⟪(u : PhysicalTorusL2 L), compactTorusDysonShiftedGenerator U 0 u⟫_ℂ).re) →
        ∀ (P T : ℝ → PhysicalTorusOperator L), StronglyMeasurable P →
        let R (τ : ℝ) := compactTorusDysonLaplace U hM hUM (1 + τ * Complex.I)
        (∀ τ, R τ - P τ = -((R τ).comp (T τ))) →
        (∀ τ, ‖R τ‖ ≤ angularTimeInvBracket τ) →
        Integrable (fun τ => angularTimeInvBracket τ ^ 2 * ‖T τ‖) →
        let a := angularFourier (fun t : ℝ => Complex.exp (t : ℂ) * χ t)
        let Δ (z : TorusResidualFrequency) := compactTorusDysonLocalizedH7Coord hL U hM hUM χ z -
          torusLocalizedResidualH7Coord L a (fun τ => torusOperatorKernelH5 hL (P τ)) z
        MemLp Δ 2 torusResidualFrequencyMeasure ∧
          Real.sqrt (∫⁻ z, ENNReal.ofReal (‖Δ z‖ ^ 2) ∂torusResidualFrequencyMeasure).toReal ≤
            C * A * L ^ 2 * ∫ τ, angularTimeInvBracket τ ^ 2 * ‖T τ‖ := by
  obtain ⟨C,hC,hResidual⟩ := torusLocalizedOperatorH7Norm_le
  obtain ⟨D,hD,hNorm⟩ := torusOperatorKernelH5_norm_le
  refine ⟨C,hC,?_⟩
  intro L hL₀ hL χ hχ hSupp
  have hχ₁ := hχ.of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)
  let ψ (t : ℝ) := Complex.exp (t : ℂ) * χ t
  obtain ⟨hψc,hψI,hHat⟩ := laplaceTimeCutoff_fourier_integrable hχ hSupp
  obtain ⟨A,hA,_,ha,hSharp⟩ := angularFourier_laplaceTimeCutoff_bound hχ₁ hSupp
  have ha' : StronglyMeasurable (angularFourier ψ) := by simpa only [ψ, mul_comm] using ha
  have hSharp' : ∀ τ, angularTimeBracket τ * ‖angularFourier ψ τ‖ ≤ A := by
    simpa only [ψ, mul_comm] using hSharp
  refine ⟨A,hA,?_⟩
  intro U M hM hUM hPos P T hP R hEq hRNorm hTI a Δ
  let J (τ : ℝ) := R τ - P τ
  let FR (τ : ℝ) := torusOperatorKernelH5 hL (R τ)
  let FP (τ : ℝ) := torusOperatorKernelH5 hL (P τ)
  let FJ (τ : ℝ) := torusOperatorKernelH5 hL (J τ)
  have hR : StronglyMeasurable R := compactTorusDysonLaplace_line_stronglyMeasurable U hM hUM
  have hJ : StronglyMeasurable J := hR.sub hP
  have hFR : StronglyMeasurable FR := (continuous_torusOperatorKernelH5 hL).comp_stronglyMeasurable hR
  have hFJ : StronglyMeasurable FJ := (continuous_torusOperatorKernelH5 hL).comp_stronglyMeasurable hJ
  have hNB (τ : ℝ) : 0 ≤ angularTimeInvBracket τ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hBr : StronglyMeasurable angularTimeInvBracket :=
    ((continuous_const.add (continuous_id.pow 2)).sqrt.inv₀
      (fun τ => (Real.sqrt_pos.mpr (by positivity : 0 < 1 + τ ^ 2)).ne')).stronglyMeasurable
  let D₀ := D * L ^ 2
  have hD₀ : 0 ≤ D₀ := mul_nonneg hD (sq_nonneg _)
  have hTR : Integrable (fun τ => angularTimeInvBracket τ * ‖FR τ‖) := by
    refine (angularTimeInvBracket_sq_integrable'.const_mul D₀).mono'
      (hBr.mul hFR.norm).aestronglyMeasurable (.of_forall fun τ => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hNB τ) (norm_nonneg _))]
    change angularTimeInvBracket τ * ‖FR τ‖ ≤ D₀ * angularTimeInvBracket τ ^ 2
    calc
      _ ≤ angularTimeInvBracket τ * (D₀ * angularTimeInvBracket τ) :=
        mul_le_mul_of_nonneg_left ((hNorm L hL (R τ)).trans
          (mul_le_mul_of_nonneg_left (hRNorm τ) hD₀)) (hNB τ)
      _ = _ := by ring
  have hTJ : Integrable (fun τ => angularTimeInvBracket τ * ‖FJ τ‖) := by
    refine (hTI.const_mul D₀).mono' (hBr.mul hFJ.norm).aestronglyMeasurable (.of_forall fun τ => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hNB τ) (norm_nonneg _))]
    change angularTimeInvBracket τ * ‖FJ τ‖ ≤ D₀ * (angularTimeInvBracket τ ^ 2 * ‖T τ‖)
    have hJNorm : ‖J τ‖ ≤ angularTimeInvBracket τ * ‖T τ‖ := by
      rw [show J τ = -((R τ).comp (T τ)) from hEq τ, norm_neg]
      exact ((R τ).opNorm_comp_le (T τ)).trans (mul_le_mul_of_nonneg_right (hRNorm τ) (norm_nonneg _))
    calc
      _ ≤ angularTimeInvBracket τ * (D₀ * (angularTimeInvBracket τ * ‖T τ‖)) :=
        mul_le_mul_of_nonneg_left ((hNorm L hL (J τ)).trans
          (mul_le_mul_of_nonneg_left hJNorm hD₀)) (hNB τ)
      _ = _ := by ring
  have hJEq (τ : ℝ) : FJ τ = FR τ - FP τ :=
    map_sub (torusOperatorKernelH5Linear hL) (R τ) (P τ)
  have hConv (σ : ℝ) :
      localizedAngularConvolution a FR σ - localizedAngularConvolution a FP σ =
        localizedAngularConvolution a FJ σ := by
    have hRσ := localizedAngularConvolution_integrable_section ha' hFR hSharp' hTR σ
    have hJσ := localizedAngularConvolution_integrable_section ha' hFJ hSharp' hTJ σ
    have hPEq (τ : ℝ) : FP τ = FR τ - FJ τ := by rw [hJEq, sub_sub_cancel]
    have hPσ : Integrable (fun τ => a (σ-τ) • FP τ) := by
      simpa only [hPEq, smul_sub] using hRσ.sub hJσ
    unfold localizedAngularConvolution
    rw [← smul_sub, ← integral_sub hRσ hPσ]
    apply congrArg (fun v : TorusOperatorH5 => ((2 * Real.pi)⁻¹ : ℂ) • v)
    apply integral_congr_ae
    exact .of_forall fun τ => by
      change a (σ-τ) • FR τ - a (σ-τ) • FP τ = a (σ-τ) • FJ τ
      rw [← smul_sub, ← hJEq]
  have hDelta : Δ = torusLocalizedResidualH7Coord L a FJ := by
    funext z
    unfold Δ compactTorusDysonLocalizedH7Coord torusLocalizedResidualH7Coord
    rw [compactTorusDyson_localized_angularFourier U hM hUM hPos hL χ hψc hψI hHat]
    change _ * localizedAngularConvolution a FR z.1 z.2 - _ * localizedAngularConvolution a FP z.1 z.2 = _
    rw [← mul_sub]
    congr 1
    rw [← Pi.sub_apply, ← lp.coeFn_sub, hConv]
  rw [hDelta]
  refine ⟨torusLocalizedResidualH7_memLp L ha' hFJ hA hSharp' hTJ, ?_⟩
  exact hResidual L hL J R T ha' hJ hA hSharp' hEq hRNorm hTI

end PAM4D
