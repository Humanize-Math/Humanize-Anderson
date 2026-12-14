import PAM4D.TorusFreeResolvent
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! Bounded measurable integral kernels act on physical Haar L². -/

open Filter Function MeasureTheory Set
open scoped BigOperators ENNReal

noncomputable section

namespace PAM4D

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

def boundedIntegralKernelFn (μ : Measure X) (K : X × X → ℂ) (f : Lp ℂ 2 μ) (x : X) : ℂ :=
  ∫ y, K (x, y) * f y ∂μ

theorem boundedIntegralKernel_slice {K : X × X → ℂ} (hK : Measurable K)
    {B : ℝ} (hB : ∀ z, ‖K z‖ ≤ B) (f : Lp ℂ 2 μ) (x : X) :
    Integrable (fun y => K (x, y) * f y) μ := by
  have hI : Integrable f μ := (Lp.memLp f).integrable (by norm_num)
  let F (y : X) := K (x, y) * f y
  have hFm : Measurable F := (hK.comp (measurable_const.prodMk measurable_id)).mul
    (Lp.stronglyMeasurable f).measurable
  refine Integrable.mono' (f := F) (hI.norm.const_mul B) hFm.aestronglyMeasurable ?_
  exact .of_forall fun y => (norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_right (hB (x, y)) (norm_nonneg _))

theorem boundedIntegralKernelFn_measurable {K : X × X → ℂ} (hK : Measurable K) (f : Lp ℂ 2 μ) :
    Measurable (boundedIntegralKernelFn μ K f) :=
  (hK.mul ((Lp.stronglyMeasurable f).measurable.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable

private theorem boundedIntegralKernelFn_norm_le {K : X × X → ℂ} (hK : Measurable K)
    {B : ℝ} (hB : ∀ z, ‖K z‖ ≤ B) (f : Lp ℂ 2 μ) (x : X) :
    ‖boundedIntegralKernelFn μ K f x‖ ≤ B * (∫ y, ‖f y‖ ∂μ) := by
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← integral_const_mul]
  exact integral_mono (boundedIntegralKernel_slice hK hB f x).norm
    (((Lp.memLp f).integrable (by norm_num)).norm.const_mul B) fun y =>
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hB (x,y)) (norm_nonneg _))

private theorem boundedIntegralKernelFn_memLp {K : X × X → ℂ} (hK : Measurable K)
    {B : ℝ} (hB : ∀ z, ‖K z‖ ≤ B) (f : Lp ℂ 2 μ) : MemLp (boundedIntegralKernelFn μ K f) 2 μ :=
  MemLp.of_bound (boundedIntegralKernelFn_measurable hK f).aestronglyMeasurable
    (B * ∫ y, ‖f y‖ ∂μ) (.of_forall (boundedIntegralKernelFn_norm_le hK hB f))

private def boundedIntegralKernelLinear {K : X × X → ℂ} (hK : Measurable K)
    {B : ℝ} (hB : ∀ z, ‖K z‖ ≤ B) : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ where
  toFun f := (boundedIntegralKernelFn_memLp hK hB f).toLp _
  map_add' f g := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (boundedIntegralKernelFn_memLp hK hB (f + g)),
      Lp.coeFn_add ((boundedIntegralKernelFn_memLp hK hB f).toLp _)
        ((boundedIntegralKernelFn_memLp hK hB g).toLp _),
      MemLp.coeFn_toLp (boundedIntegralKernelFn_memLp hK hB f),
      MemLp.coeFn_toLp (boundedIntegralKernelFn_memLp hK hB g)] with x hx hAdd hf hg
    rw [hx, hAdd]
    simp only [Pi.add_apply, hf, hg]
    unfold boundedIntegralKernelFn
    rw [← integral_add (boundedIntegralKernel_slice hK hB f x) (boundedIntegralKernel_slice hK hB g x)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add f g] with y hy
    simp only [hy, Pi.add_apply, mul_add]
  map_smul' c f := by
    change (boundedIntegralKernelFn_memLp hK hB (c • f)).toLp _ =
      c • (boundedIntegralKernelFn_memLp hK hB f).toLp _
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (boundedIntegralKernelFn_memLp hK hB (c • f)),
      Lp.coeFn_smul c ((boundedIntegralKernelFn_memLp hK hB f).toLp _),
      MemLp.coeFn_toLp (boundedIntegralKernelFn_memLp hK hB f)] with x hx hSm hf
    rw [hx, hSm]
    change boundedIntegralKernelFn μ K (c • f) x = c * ((boundedIntegralKernelFn_memLp hK hB f).toLp _ x)
    rw [hf]
    unfold boundedIntegralKernelFn
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul c f] with y hy
    simp only [hy, Pi.smul_apply, smul_eq_mul, mul_left_comm]

private def finiteHaarL2L1Factor (μ : Measure X) : ℝ :=
  (μ univ ^ ((1 / 2 : ℝ))).toReal

private theorem l2_integral_norm_le (f : Lp ℂ 2 μ) :
    (∫ x, ‖f x‖ ∂μ) ≤ finiteHaarL2L1Factor μ * ‖f‖ := by
  have hCompare := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μ)
    (p := 1) (q := 2) (by norm_num) (Lp.aestronglyMeasurable f)
  have hExp : (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) = (1 / 2 : ℝ) := by norm_num
  rw [hExp, eLpNorm_one_eq_lintegral_enorm] at hCompare
  have hFin : eLpNorm f 2 μ * μ univ ^ ((1 / 2 : ℝ)) ≠ ∞ :=
    ENNReal.mul_ne_top (Lp.eLpNorm_ne_top f)
      ((ENNReal.rpow_lt_top_of_nonneg (by norm_num) (measure_ne_top _ _)).ne)
  have hInt : (∫⁻ x, ‖f x‖ₑ ∂μ).toReal = ∫ x, ‖f x‖ ∂μ := by
    have hI : Integrable f μ := (Lp.memLp f).integrable (by norm_num)
    simp only [← ofReal_norm]
    rw [← ofReal_integral_eq_lintegral_ofReal hI.norm (.of_forall fun _ => norm_nonneg _),
      ENNReal.toReal_ofReal (integral_nonneg (fun _ => norm_nonneg _))]
  have h := ENNReal.toReal_mono hFin hCompare
  simpa only [hInt, ENNReal.toReal_mul, finiteHaarL2L1Factor, Lp.norm_def, mul_comm] using h

/-- Every bounded measurable kernel on a finite space defines a bounded
operator on the true L² equivalence classes. -/
def boundedIntegralKernelOperator {K : X × X → ℂ} (hK : Measurable K)
    {B : ℝ} (hB₀ : 0 ≤ B) (hB : ∀ z, ‖K z‖ ≤ B) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  let E : ℝ := (measureUnivNNReal μ : ℝ) ^ (2 : ℝ≥0∞).toReal⁻¹
  (boundedIntegralKernelLinear hK hB).mkContinuous
    (E * (B * finiteHaarL2L1Factor μ)) (fun f => by
      let D := B * (∫ y, ‖f y‖ ∂μ)
      have hD : 0 ≤ D := mul_nonneg hB₀ (integral_nonneg (fun _ => norm_nonneg _))
      have hb := Lp.norm_le_of_ae_bound (p := 2) hD (f := boundedIntegralKernelLinear hK hB f) (by
        filter_upwards [MemLp.coeFn_toLp (boundedIntegralKernelFn_memLp hK hB f)] with x hx
        rw [show boundedIntegralKernelLinear hK hB f x = boundedIntegralKernelFn μ K f x from hx]
        exact boundedIntegralKernelFn_norm_le hK hB f x)
      refine hb.trans ?_
      change E * D ≤ _
      calc
        _ ≤ E * (B * (finiteHaarL2L1Factor μ * ‖f‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (l2_integral_norm_le f) hB₀) (by
            dsimp [E]
            positivity)
        _ = _ := by ring)

theorem boundedIntegralKernelOperator_coe {K : X × X → ℂ} (hK : Measurable K)
    {B : ℝ} (hB₀ : 0 ≤ B) (hB : ∀ z, ‖K z‖ ≤ B) (f : Lp ℂ 2 μ) :
    (⇑(boundedIntegralKernelOperator hK hB₀ hB f)) =ᵐ[μ] boundedIntegralKernelFn μ K f :=
  MemLp.coeFn_toLp (boundedIntegralKernelFn_memLp hK hB f)

/-- A kernel dominated by a multiple of a nonnegative contraction
kernel has the corresponding L² operator bound. -/
theorem boundedIntegralKernelOperator_norm_le_of_domination {K : X × X → ℂ} (hK : Measurable K)
    {B : ℝ} (hB₀ : 0 ≤ B) (hB : ∀ z, ‖K z‖ ≤ B)
    {P : X × X → ℝ} (hP : Measurable P) {D : ℝ} (hD₀ : 0 ≤ D)
    (hPD : ∀ z, ‖P z‖ ≤ D) (hP₀ : ∀ z, 0 ≤ P z)
    (hCont : ‖boundedIntegralKernelOperator (μ := μ) (Complex.continuous_ofReal.measurable.comp hP)
      hD₀ (fun z => by simpa only [Function.comp_apply, Complex.norm_real] using hPD z)‖ ≤ 1)
    {A : ℝ} (hA : 0 ≤ A) (hDom : ∀ z, ‖K z‖ ≤ A * P z) :
    ‖boundedIntegralKernelOperator (μ := μ) hK hB₀ hB‖ ≤ A := by
  let Q : X × X → ℂ := fun z => P z
  let hQ : Measurable Q := Complex.continuous_ofReal.measurable.comp hP
  let hQD (z : X × X) : ‖Q z‖ ≤ D := by simpa only [Q, Complex.norm_real] using hPD z
  let T := boundedIntegralKernelOperator (μ := μ) hQ hD₀ hQD
  apply ContinuousLinearMap.opNorm_le_bound _ hA
  intro f
  let f₀ (x : X) : ℂ := (‖f x‖ : ℝ)
  have hf₀ : MemLp f₀ 2 μ := by
    have hfM : Measurable f₀ :=
      Complex.continuous_ofReal.measurable.comp (Lp.stronglyMeasurable f).measurable.norm
    refine (Lp.memLp f).norm.mono' hfM.aestronglyMeasurable (.of_forall fun x => ?_)
    simp only [f₀, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), le_rfl]
  let g := hf₀.toLp f₀
  have hg := hf₀.coeFn_toLp
  have hgNorm : ‖g‖ = ‖f‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    apply eLpNorm_congr_norm_ae
    filter_upwards [hg] with x hx
    change ‖g x‖ = ‖f x‖
    rw [show g x = f₀ x from hx]
    simp only [f₀, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
  refine (Lp.norm_le_mul_norm_of_ae_le_mul (p := 2) (f := boundedIntegralKernelOperator hK hB₀ hB f)
    (g := T g) (c := A) ?_).trans ?_
  · filter_upwards [boundedIntegralKernelOperator_coe hK hB₀ hB f,
      boundedIntegralKernelOperator_coe hQ hD₀ hQD g] with x hx hTx
    rw [hx, show (T g) x = boundedIntegralKernelFn μ Q g x from hTx]
    have hTx' : boundedIntegralKernelFn μ Q g x =
        ((∫ y, P (x, y) * ‖f y‖ ∂μ) : ℝ) := by
      rw [← integral_complex_ofReal, boundedIntegralKernelFn]
      apply integral_congr_ae
      filter_upwards [hg] with y hy
      rw [show g y = f₀ y from hy]
      simp only [Q, f₀, Complex.ofReal_mul]
    have hNon : 0 ≤ ∫ y, P (x, y) * ‖f y‖ ∂μ :=
      integral_nonneg (fun _ => mul_nonneg (hP₀ _) (norm_nonneg _))
    rw [hTx', Complex.norm_real, Real.norm_of_nonneg hNon]
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← integral_const_mul]
    have hPI : Integrable (fun y => A * (P (x, y) * ‖f y‖)) μ := by
      have hF : Measurable (fun y => A * (P (x, y) * ‖f y‖)) :=
        ((hP.comp (measurable_const.prodMk measurable_id)).mul
          (Lp.stronglyMeasurable f).measurable.norm).const_mul A
      refine (((Lp.memLp f).integrable (by norm_num)).norm.const_mul (A * D)).mono'
        (f := fun y => A * (P (x, y) * ‖f y‖)) hF.aestronglyMeasurable (.of_forall fun y => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg hA (mul_nonneg (hP₀ _) (norm_nonneg _))), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ((Real.le_norm_self _).trans (hPD (x,y))) hA) (norm_nonneg _)
    exact integral_mono (boundedIntegralKernel_slice hK hB f x).norm hPI fun y =>
      (norm_mul_le _ _).trans (by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hDom (x,y)) (norm_nonneg _))
  · refine mul_le_mul_of_nonneg_left ((T.le_opNorm g).trans ?_) hA
    rw [hgNorm]
    exact (mul_le_mul_of_nonneg_right hCont (norm_nonneg _)).trans_eq (one_mul _)

end PAM4D
