import PAM4D.TorusBoundedIntegralKernel

/-! Fubini composition of literal bounded kernels on a finite
measure space. -/

open Filter Function MeasureTheory
open scoped BigOperators ENNReal

noncomputable section

namespace PAM4D

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

def boundedKernelCompose (μ : Measure X) (K J : X × X → ℂ) (z : X × X) : ℂ :=
  ∫ u, K (z.1,u) * J (u,z.2) ∂μ

theorem boundedIntegralKernelOperator_congr {K J : X × X → ℂ} (hK : Measurable K) (hJ : Measurable J)
    {B D : ℝ} (hB₀ : 0 ≤ B) (hD₀ : 0 ≤ D) (hB : ∀ z, ‖K z‖ ≤ B) (hD : ∀ z, ‖J z‖ ≤ D)
    (hEq : ∀ z, K z = J z) :
    boundedIntegralKernelOperator (μ := μ) hK hB₀ hB = boundedIntegralKernelOperator hJ hD₀ hD := by
  have h : K = J := funext hEq
  subst J
  rfl

theorem boundedKernelCompose_measurable {K J : X × X → ℂ} (hK : Measurable K) (hJ : Measurable J) :
    Measurable (boundedKernelCompose μ K J) := by
  have h1 : Measurable (fun z : (X × X) × X => (z.1.1,z.2)) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have h2 : Measurable (fun z : (X × X) × X => (z.2,z.1.2)) :=
    measurable_snd.prodMk (measurable_snd.comp measurable_fst)
  exact ((hK.comp h1).mul (hJ.comp h2)).stronglyMeasurable.integral_prod_right'.measurable

theorem boundedKernelCompose_family_measurable {Y : Type*} [MeasurableSpace Y]
    {K J : Y → X × X → ℂ} (hK : Measurable (Function.uncurry K))
    (hJ : Measurable (Function.uncurry J)) :
    Measurable (fun z : Y × (X × X) => boundedKernelCompose μ (K z.1) (J z.1) z.2) := by
  have h1 : Measurable (fun z : (Y × (X × X)) × X => (z.1.1,z.1.2.1,z.2)) :=
    (measurable_fst.comp measurable_fst).prodMk
      ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd)
  have h2 : Measurable (fun z : (Y × (X × X)) × X => (z.1.1,z.2,z.1.2.2)) :=
    (measurable_fst.comp measurable_fst).prodMk
      (measurable_snd.prodMk (measurable_snd.comp (measurable_snd.comp measurable_fst)))
  exact ((hK.comp h1).mul (hJ.comp h2)).stronglyMeasurable.integral_prod_right'.measurable

theorem boundedIntegralKernelOperator_mul {K J : X × X → ℂ} (hK : Measurable K) (hJ : Measurable J)
    {B D E : ℝ} (hB₀ : 0 ≤ B) (hD₀ : 0 ≤ D) (hE₀ : 0 ≤ E)
    (hB : ∀ z, ‖K z‖ ≤ B) (hD : ∀ z, ‖J z‖ ≤ D) (hE : ∀ z, ‖boundedKernelCompose μ K J z‖ ≤ E) :
    boundedIntegralKernelOperator (μ := μ) hK hB₀ hB * boundedIntegralKernelOperator hJ hD₀ hD =
      boundedIntegralKernelOperator (boundedKernelCompose_measurable hK hJ) hE₀ hE := by
  let T := boundedIntegralKernelOperator (μ := μ) hK hB₀ hB
  let S := boundedIntegralKernelOperator (μ := μ) hJ hD₀ hD
  let R := boundedIntegralKernelOperator (μ := μ) (boundedKernelCompose_measurable hK hJ) hE₀ hE
  ext f : 1
  change T (S f) = R f
  apply Lp.ext
  filter_upwards [boundedIntegralKernelOperator_coe hK hB₀ hB (S f),
    boundedIntegralKernelOperator_coe (boundedKernelCompose_measurable hK hJ) hE₀ hE f]
    with x hTx hRx
  rw [show T (S f) x = _ from hTx, show R f x = _ from hRx]
  let F (z : X × X) := K (x,z.1) * J z * f z.2
  have hF : Measurable F := ((hK.comp (measurable_const.prodMk measurable_fst)).mul hJ).mul
    ((Lp.stronglyMeasurable f).measurable.comp measurable_snd)
  have hI : Integrable f μ := (Lp.memLp f).integrable (by norm_num)
  have hDom : Integrable (fun z : X × X => (B * D) * ‖f z.2‖) (μ.prod μ) :=
    (integrable_const (B * D)).mul_prod hI.norm
  have hFI : Integrable F (μ.prod μ) := Integrable.mono' hDom hF.aestronglyMeasurable
    (.of_forall fun z => by
      simp only [F, norm_mul]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (hB (x,z.1)) (hD z) (norm_nonneg _) hB₀) (norm_nonneg _))
  calc
    _ = ∫ u, K (x,u) * (∫ y, J (u,y) * f y ∂μ) ∂μ :=
      integral_congr_ae ((boundedIntegralKernelOperator_coe hJ hD₀ hD f).mono (fun u hu => by
        rw [show S f u = boundedIntegralKernelFn μ J f u from hu]
        rfl))
    _ = ∫ u, ∫ y, F (u,y) ∂μ ∂μ := by
      apply integral_congr_ae
      exact .of_forall fun u => by simp only [F, mul_assoc, integral_const_mul]
    _ = ∫ y, ∫ u, F (u,y) ∂μ ∂μ :=
      integral_integral_swap hFI
    _ = _ := by
      apply integral_congr_ae
      exact .of_forall fun y => by simp only [F, integral_mul_const, boundedKernelCompose, boundedIntegralKernelFn]

/-- Inserting a bounded pointwise multiplier on the input side of an
integral kernel multiplies the second kernel coordinate. -/
theorem boundedIntegralKernelOperator_mul_pointwise {K : X × X → ℂ} (hK : Measurable K)
    {B E : ℝ} (hB₀ : 0 ≤ B) (hE₀ : 0 ≤ E) (hB : ∀ z, ‖K z‖ ≤ B)
    {U : X → ℂ} (hU : Measurable U) (W : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    (hW : ∀ f, (⇑(W f)) =ᵐ[μ] fun x => U x * f x)
    (hE : ∀ z, ‖K z * U z.2‖ ≤ E) :
    boundedIntegralKernelOperator (μ := μ) hK hB₀ hB * W =
      boundedIntegralKernelOperator (K := fun z => K z * U z.2) (hK.mul (hU.comp measurable_snd)) hE₀ hE := by
  let hJ : Measurable (fun z => K z * U z.2) := hK.mul (hU.comp measurable_snd)
  let T := boundedIntegralKernelOperator (μ := μ) hK hB₀ hB
  let R := boundedIntegralKernelOperator (μ := μ) hJ hE₀ hE
  ext f : 1
  change T (W f) = R f
  apply Lp.ext
  filter_upwards [boundedIntegralKernelOperator_coe hK hB₀ hB (W f), boundedIntegralKernelOperator_coe hJ hE₀ hE f]
    with x hTx hRx
  rw [show T (W f) x = _ from hTx, show R f x = _ from hRx]
  apply integral_congr_ae
  filter_upwards [hW f] with y hy
  change K (x,y) * W f y = (K (x,y) * U y) * f y
  rw [hy, mul_assoc]

end PAM4D
