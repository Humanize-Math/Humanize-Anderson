import FixedMass.RareBesselTest
import FixedMass.RareMollifiedSobolev

/-! Bessel convolution of compact smooth tests gives bounded smooth
global tests, with the needed derivatives in L². -/

open ContinuousLinearMap Filter Function MeasureTheory PAM4D Set TopologicalSpace
open scoped BigOperators Convolution ContDiff ENNReal Topology

noncomputable section
namespace FixedMass

set_option maxHeartbeats 550000
set_option maxRecDepth 3000

theorem rareBesselConvolution_eq_rareMollify (g : Coordinates 4 → ℝ) :
    rareBesselConvolution g = rareMollify g rareBesselKernel := by
  funext x
  have h := integral_sub_left_eq_self (fun y => rareBesselKernel y*g (x-y))
    (volume : Measure (Coordinates 4)) x
  simpa only [rareBesselConvolution,rareMollify,sub_sub_cancel] using h

theorem rareBesselConvolution_eq_convolution (g : Coordinates 4 → ℝ) :
    rareBesselConvolution g = g ⋆[lsmul ℝ ℝ, volume] rareBesselKernel := by
  funext x
  simp only [rareBesselConvolution,convolution_lsmul,smul_eq_mul,mul_comm]

theorem rareBesselConvolution_nonneg {g : Coordinates 4 → ℝ} (hg : ∀ x, 0 ≤ g x)
    (x : Coordinates 4) : 0 ≤ rareBesselConvolution g x :=
  integral_nonneg (fun y => mul_nonneg (rareBesselKernel_nonneg (x-y)) (hg y))

theorem rareBesselConvolution_integrable {g : Coordinates 4 → ℝ} (hg : Integrable g) :
    Integrable (rareBesselConvolution g) := by
  rw [rareBesselConvolution_eq_convolution]
  exact hg.integrable_convolution (lsmul ℝ ℝ) integrable_rareBesselKernel

theorem rareBesselKernel_integrable_sub_left (x : Coordinates 4) :
    Integrable (fun y => rareBesselKernel (x-y)) :=
  ((rare_measurePreserving_sub_left x).integrable_comp
    measurable_rareBesselKernel.aestronglyMeasurable).2 integrable_rareBesselKernel

theorem rareBesselConvolution_integrable_row_of_bounded {g : Coordinates 4 → ℝ}
    (hg : AEStronglyMeasurable g volume) {A : ℝ} (hA : ∀ y, ‖g y‖ ≤ A)
    (x : Coordinates 4) : Integrable (fun y => rareBesselKernel (x-y)*g y) := by
  refine ((rareBesselKernel_integrable_sub_left x).mul_const A).mono'
    ((measurable_rareBesselKernel.comp (measurable_const.sub measurable_id)).aestronglyMeasurable.mul hg)
    (.of_forall fun y => ?_)
  rw [norm_mul,Real.norm_of_nonneg (rareBesselKernel_nonneg _)]
  exact mul_le_mul_of_nonneg_left (hA y) (rareBesselKernel_nonneg _)

theorem rareBesselConvolution_bound {g : Coordinates 4 → ℝ}
    {A : ℝ} (hA : ∀ y, ‖g y‖ ≤ A) (x : Coordinates 4) :
    ‖rareBesselConvolution g x‖ ≤ A := by
  unfold rareBesselConvolution
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
    (.of_forall fun _ => norm_nonneg _) ((rareBesselKernel_integrable_sub_left x).mul_const A)
    (.of_forall fun y => ?_)).trans_eq ?_)
  · change ‖rareBesselKernel (x-y)*g y‖ ≤ rareBesselKernel (x-y)*A
    rw [norm_mul,Real.norm_of_nonneg (rareBesselKernel_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hA y) (rareBesselKernel_nonneg _)
  · rw [integral_mul_const,integral_sub_left_eq_self rareBesselKernel volume x,integral_rareBesselKernel,one_mul]

theorem rareBesselConvolution_memLp_two_of_integrable_of_bounded {g : Coordinates 4 → ℝ}
    (hg : Integrable g) {A : ℝ} (hA : ∀ x, ‖g x‖ ≤ A) :
    MemLp (rareBesselConvolution g) 2 volume := by
  have hL := rareBesselConvolution_integrable hg
  refine (memLp_two_iff_integrable_sq hL.aestronglyMeasurable).2 ?_
  refine (hL.norm.mul_const A).mono' (hL.aestronglyMeasurable.pow 2) (.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _),← sq_abs (rareBesselConvolution g x),← Real.norm_eq_abs,pow_two]
  exact mul_le_mul_of_nonneg_left (rareBesselConvolution_bound hA x) (norm_nonneg _)

theorem rareBesselConvolution_contDiff {g : Coordinates 4 → ℝ}
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) : ContDiff ℝ ∞ (rareBesselConvolution g) := by
  rw [rareBesselConvolution_eq_rareMollify]
  exact continuousDiff_rareMollify hg hc integrable_rareBesselKernel.locallyIntegrable

theorem rareDirectionalDerivative_rareBesselConvolution {g : Coordinates 4 → ℝ}
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (d : Coordinates 4) :
    rareDirectionalDerivative d (rareBesselConvolution g) =
      rareBesselConvolution (rareDirectionalDerivative d g) := by
  rw [rareBesselConvolution_eq_rareMollify,rareDirectionalDerivative_rareMollify hg hc
    integrable_rareBesselKernel.locallyIntegrable,rareBesselConvolution_eq_rareMollify]

theorem rareStrongNegLaplacian_rareBesselConvolution {g : Coordinates 4 → ℝ}
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    rareStrongNegLaplacian (rareBesselConvolution g) =
      rareBesselConvolution (rareStrongNegLaplacian g) := by
  rw [rareBesselConvolution_eq_rareMollify,rareStrongNegLaplacian_rareMollify hg hc
    integrable_rareBesselKernel.locallyIntegrable,rareBesselConvolution_eq_rareMollify]

theorem rareBesselConvolution_test_memLp_two {g : Coordinates 4 → ℝ}
    (hg : Continuous g) (hc : HasCompactSupport g) :
    MemLp (rareBesselConvolution g) 2 volume := by
  obtain ⟨A,hA⟩ := hc.exists_bound_of_continuousOn hg.continuousOn
  refine rareBesselConvolution_memLp_two_of_integrable_of_bounded (hg.integrable_of_hasCompactSupport hc)
    (A := max A 0) (fun x => ?_)
  by_cases hx : x ∈ tsupport g
  · exact (hA x hx).trans (le_max_left _ _)
  · have h₀ : g x = 0 := by
      by_contra hn
      exact hx (subset_tsupport _ hn)
    rw [h₀,norm_zero]
    exact le_max_right _ _

theorem rareBesselConvolution_test_resolves (k : RareWeakPDETest) (x : Coordinates 4) :
    rareBesselConvolution k.value x+rareStrongNegLaplacian (rareBesselConvolution k.value) x = k.value x := by
  rw [rareStrongNegLaplacian_rareBesselConvolution k.smooth k.compact,rareStrongNegLaplacian_eq_test k]
  rw [← rareBesselConvolution_test_operator_eq k x]
  have hA := exists_rareWeakPDETest_bound k
  obtain ⟨A,_,hA⟩ := hA
  obtain ⟨B,hB⟩ := k.hasCompactSupport_negativeLaplacian.exists_bound_of_continuousOn
    k.continuous_negativeLaplacian.continuousOn
  have hB' (y : Coordinates 4) : ‖k.negativeLaplacian y‖ ≤ max B 0 := by
    by_cases hy : y ∈ tsupport k.negativeLaplacian
    · exact (hB y hy).trans (le_max_left _ _)
    · have h₀ : k.negativeLaplacian y = 0 := by
        by_contra hn
        exact hy (subset_tsupport _ hn)
      simp [h₀]
  simp only [rareBesselConvolution,mul_add]
  exact (integral_add (rareBesselConvolution_integrable_row_of_bounded
    k.smooth.continuous.aestronglyMeasurable hA x)
    (rareBesselConvolution_integrable_row_of_bounded k.continuous_negativeLaplacian.aestronglyMeasurable hB' x)).symm

end FixedMass
