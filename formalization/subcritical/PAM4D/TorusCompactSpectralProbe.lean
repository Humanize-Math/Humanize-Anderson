import PAM4D.TorusResidualInversion
import PAM4D.TorusGaussianCoordinateTransfer
import PAM4D.AngularRandomConvolution
import PAM4D.TorusMassWardExpectation

/-! Physical scalar modes of the time-localized compact H⁻⁷ coordinates. -/

open Function MeasureTheory Filter Set
open scoped Classical ENNReal FourierTransform

noncomputable section
namespace PAM4D

variable {L : ℝ} [Fact (0 < L)]
local notation "Op" => PhysicalTorusL2 L →L[ℂ] PhysicalTorusL2 L

def torusCompactOperatorWeight (L : ℝ) (z : TorusResidualFrequency) : ℝ :=
  Real.sqrt (torusResidualH7toH5Weight L z)*Real.sqrt (torusOperatorH5Weight L z.2.1 z.2.2)

def torusH5ModeEvaluation (kl : Grid 4 × Grid 4) : TorusOperatorH5 →L[ℂ] ℂ :=
  (show TorusOperatorH5 →ₗ[ℂ] ℂ from
    { toFun := fun f => f kl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }).mkContinuous 1 (fun f => by
        simpa only [one_mul] using lp.norm_apply_le_norm (by norm_num : (2:ℝ≥0∞) ≠ 0) f kl)

theorem torusH5ModeEvaluation_apply (kl : Grid 4 × Grid 4) (f : TorusOperatorH5) :
    torusH5ModeEvaluation kl f = f kl := rfl

theorem torusLocalizedResidualH7Coord_operatorMode (hL : 1 ≤ L) (a : ℝ → ℂ) (J : ℝ → Op)
    (z : TorusResidualFrequency)
    (hI : Integrable (fun τ => a (z.1-τ) • torusOperatorKernelH5 hL (J τ))) :
    torusLocalizedResidualH7Coord L a (fun τ => torusOperatorKernelH5 hL (J τ)) z =
      (torusCompactOperatorWeight L z : ℂ) *
        localizedAngularConvolution a (fun τ => torusOperatorKernelCoeff (J τ) z.2.1 z.2.2) z.1 := by
  let e := torusH5ModeEvaluation z.2
  have hi := e.integral_comp_comm hI
  unfold torusLocalizedResidualH7Coord localizedAngularConvolution
  change (Real.sqrt (torusResidualH7toH5Weight L z) : ℂ) *
      e (((2*Real.pi)⁻¹ : ℂ) • ∫ τ, a (z.1-τ) • torusOperatorKernelH5 hL (J τ)) =
    (torusCompactOperatorWeight L z : ℂ) *
      (((2*Real.pi)⁻¹ : ℂ) • ∫ τ, a (z.1-τ) • torusOperatorKernelCoeff (J τ) z.2.1 z.2.2)
  rw [map_smul,← hi]
  simp only [map_smul,e,torusH5ModeEvaluation_apply,torusOperatorKernelH5_apply,torusOperatorH5Coord,smul_eq_mul]
  have h (τ : ℝ) : a (z.1-τ)*((Real.sqrt (torusOperatorH5Weight L z.2.1 z.2.2):ℂ)*
      torusOperatorKernelCoeff (J τ) z.2.1 z.2.2) =
      (Real.sqrt (torusOperatorH5Weight L z.2.1 z.2.2):ℂ)*
        (a (z.1-τ)*torusOperatorKernelCoeff (J τ) z.2.1 z.2.2) := by ring
  simp_rw [h,integral_const_mul,torusCompactOperatorWeight,Complex.ofReal_mul]
  ring

theorem torusLocalizedResidualH7Coord_operatorMode_cutoff (hL : 1 ≤ L) (a : ℝ → ℂ) (J : ℝ → Op)
    (z : TorusResidualFrequency) {D : ℝ}
    (hI : IntegrableOn (fun τ => a (z.1-τ) • torusOperatorKernelH5 hL (J τ)) (Icc (-D) D)) :
    torusLocalizedResidualH7Coord L a (fun τ => (Icc (-D) D).indicator J τ |> torusOperatorKernelH5 hL) z =
      (torusCompactOperatorWeight L z : ℂ)*((2*Real.pi)⁻¹ : ℂ) *
        ∫ τ in Icc (-D) D, a (z.1-τ)*torusOperatorKernelCoeff (J τ) z.2.1 z.2.2 := by
  let I := Icc (-D) D
  have hI₀ (τ : ℝ) : a (z.1-τ) • torusOperatorKernelH5 hL (I.indicator J τ) =
      I.indicator (fun τ => a (z.1-τ) • torusOperatorKernelH5 hL (J τ)) τ := by
    by_cases h : τ ∈ I
    · rw [indicator_of_mem h,indicator_of_mem h]
    · rw [indicator_of_not_mem h,indicator_of_not_mem h]
      change a (z.1-τ) • torusOperatorKernelH5Linear hL 0 = 0
      rw [map_zero,smul_zero]
  have hi : Integrable (fun τ => a (z.1-τ) • torusOperatorKernelH5 hL (I.indicator J τ)) := by
    simp_rw [hI₀]
    exact hI.integrable_indicator measurableSet_Icc
  rw [torusLocalizedResidualH7Coord_operatorMode hL a _ z hi,localizedAngularConvolution,smul_eq_mul,← mul_assoc,
    ← integral_indicator measurableSet_Icc]
  apply congrArg (fun x : ℂ => (torusCompactOperatorWeight L z : ℂ)*((2*Real.pi)⁻¹ : ℂ)*x)
  apply integral_congr_ae
  refine .of_forall fun τ => ?_
  change a (z.1-τ) • torusOperatorKernelCoeff (I.indicator J τ) z.2.1 z.2.2 =
    I.indicator (fun τ => a (z.1-τ)*torusOperatorKernelCoeff (J τ) z.2.1 z.2.2) τ
  by_cases h : τ ∈ I
  · rw [indicator_of_mem h,indicator_of_mem h,smul_eq_mul]
  · rw [indicator_of_not_mem h,indicator_of_not_mem h]
    change a (z.1-τ) • torusOperatorKernelCoeffCLM (L := L) z.2.1 z.2.2 0 = 0
    rw [map_zero,smul_zero]

end PAM4D
