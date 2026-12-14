import PAM4D.BoundedKernelFamily
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Bochner integration commutes with the bounded integral-kernel
operator for uniformly bounded measurable kernel families. -/

open Filter Function MeasureTheory Set
open scoped BigOperators ENNReal InnerProductSpace ComplexConjugate

noncomputable section

namespace PAM4D

variable {X J : Type*} [MeasurableSpace X] [MeasurableSpace J]
variable {μ : Measure X} [IsFiniteMeasure μ] {ν : Measure J} [IsFiniteMeasure ν]

theorem boundedIntegralKernelOperator_inner {K : X × X → ℂ} (hK : Measurable K)
    {B : ℝ} (hB₀ : 0 ≤ B) (hB : ∀ z, ‖K z‖ ≤ B) (f g : Lp ℂ 2 μ) :
    ⟪g, boundedIntegralKernelOperator hK hB₀ hB f⟫_ℂ =
      ∫ z, conj (g z.1) * K z * f z.2 ∂μ.prod μ := by
  let F (z : X × X) := conj (g z.1) * K z * f z.2
  have hg : Measurable (g : X → ℂ) := (Lp.stronglyMeasurable g).measurable
  have hf : Measurable (f : X → ℂ) := (Lp.stronglyMeasurable f).measurable
  have hC : Measurable (fun x => conj (g x)) := Complex.continuous_conj.measurable.comp hg
  have hF : Measurable F := ((hC.comp measurable_fst).mul hK).mul (hf.comp measurable_snd)
  have hGI : Integrable g μ := (Lp.memLp g).integrable (by norm_num)
  have hFI : Integrable f μ := (Lp.memLp f).integrable (by norm_num)
  have hFI' : Integrable F (μ.prod μ) := Integrable.mono'
    ((hGI.norm.mul_const B).mul_prod hFI.norm) hF.aestronglyMeasurable (.of_forall fun z => by
      simp only [F, norm_mul, Complex.norm_conj]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hB z) (norm_nonneg _)) (norm_nonneg _))
  rw [MeasureTheory.L2.inner_def, integral_prod _ hFI']
  apply integral_congr_ae
  filter_upwards [boundedIntegralKernelOperator_coe hK hB₀ hB f] with x hx
  rw [RCLike.inner_apply', hx]
  change conj (g x) * (∫ y, K (x,y) * f y ∂μ) = ∫ y, F (x,y) ∂μ
  simp only [F, mul_assoc, integral_const_mul]

def boundedKernelAverage (ν : Measure J) (K : J × (X × X) → ℂ) (z : X × X) : ℂ :=
  ∫ j, K (j,z) ∂ν

theorem boundedKernelAverage_measurable {K : J × (X × X) → ℂ} (hK : Measurable K) :
    Measurable (boundedKernelAverage ν K) :=
  hK.stronglyMeasurable.integral_prod_left'.measurable

omit [MeasurableSpace X] in
theorem boundedKernelAverage_norm_le {K : J × (X × X) → ℂ} {B : ℝ}
    (hB : ∀ j z, ‖K (j,z)‖ ≤ B) (z : X × X) :
    ‖boundedKernelAverage ν K z‖ ≤ ν.real univ * B := by
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← smul_eq_mul, ← integral_const]
  exact integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _)
    (integrable_const B) (.of_forall fun j => hB j z)

/-- Take a Bochner integral of bounded kernel operators by integrating
their actual kernels. -/
theorem boundedIntegralKernelOperator_integral {K : J × (X × X) → ℂ} (hK : Measurable K)
    {B : ℝ} (hB₀ : 0 ≤ B) (hB : ∀ j z, ‖K (j,z)‖ ≤ B)
    (hI : Integrable (fun j => boundedIntegralKernelOperator (μ := μ)
      (K := fun z => K (j,z)) (hK.comp (measurable_const.prodMk measurable_id)) hB₀ (hB j)) ν) :
    (∫ j, boundedIntegralKernelOperator (μ := μ) (K := fun z => K (j,z))
      (hK.comp (measurable_const.prodMk measurable_id)) hB₀ (hB j) ∂ν) =
      boundedIntegralKernelOperator (μ := μ) (boundedKernelAverage_measurable (ν := ν) hK)
        (mul_nonneg (MeasureTheory.measureReal_nonneg (μ := ν)) hB₀)
        (boundedKernelAverage_norm_le (ν := ν) hB) := by
  let hJ (j : J) : Measurable (fun z : X × X => K (j,z)) := hK.comp (measurable_const.prodMk measurable_id)
  let T (j : J) := boundedIntegralKernelOperator (μ := μ) (hJ j) hB₀ (hB j)
  let D := boundedKernelAverage ν K
  let R := boundedIntegralKernelOperator (μ := μ) (boundedKernelAverage_measurable (ν := ν) hK)
    (mul_nonneg (MeasureTheory.measureReal_nonneg (μ := ν)) hB₀)
    (boundedKernelAverage_norm_le (ν := ν) hB)
  ext f : 1
  change (∫ j, T j ∂ν) f = R f
  apply ext_inner_left ℂ
  intro g
  let S := (innerSL ℂ g).comp (ContinuousLinearMap.apply ℂ (Lp ℂ 2 μ) f)
  change S (∫ j, T j ∂ν) = ⟪g, R f⟫_ℂ
  rw [← S.integral_comp_comm hI]
  change (∫ j, S (T j) ∂ν) = ⟪g, R f⟫_ℂ
  have hInner (j : J) : S (T j) = ∫ z, conj (g z.1) * K (j,z) * f z.2 ∂μ.prod μ :=
    boundedIntegralKernelOperator_inner (hJ j) hB₀ (hB j) f g
  simp_rw [hInner]
  rw [boundedIntegralKernelOperator_inner (boundedKernelAverage_measurable (ν := ν) hK)
    (mul_nonneg (MeasureTheory.measureReal_nonneg (μ := ν)) hB₀) (boundedKernelAverage_norm_le (ν := ν) hB)]
  let F (z : J × (X × X)) := conj (g z.2.1) * K z * f z.2.2
  have hg : Measurable (g : X → ℂ) := (Lp.stronglyMeasurable g).measurable
  have hf : Measurable (f : X → ℂ) := (Lp.stronglyMeasurable f).measurable
  have hC : Measurable (fun x => conj (g x)) := Complex.continuous_conj.measurable.comp hg
  have hF : Measurable F := ((hC.comp (measurable_fst.comp measurable_snd)).mul hK).mul
    (hf.comp (measurable_snd.comp measurable_snd))
  have hGI : Integrable g μ := (Lp.memLp g).integrable (by norm_num)
  have hFI : Integrable f μ := (Lp.memLp f).integrable (by norm_num)
  have hDom : Integrable (fun z : J × (X × X) => B * (‖g z.2.1‖ * ‖f z.2.2‖)) (ν.prod (μ.prod μ)) :=
    (integrable_const B).mul_prod (hGI.norm.mul_prod hFI.norm)
  have hFI' : Integrable F (ν.prod (μ.prod μ)) := Integrable.mono' hDom hF.aestronglyMeasurable
    (.of_forall fun z => by
      simp only [F, norm_mul, Complex.norm_conj, mul_left_comm B, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hB z.1 z.2) (norm_nonneg _)) (norm_nonneg _))
  calc
    _ = ∫ z, ∫ j, F (j,z) ∂ν ∂μ.prod μ := integral_integral_swap hFI'
    _ = _ := by
      apply integral_congr_ae
      exact .of_forall fun z => by simp only [F, integral_mul_const, integral_const_mul, boundedKernelAverage]

end PAM4D
