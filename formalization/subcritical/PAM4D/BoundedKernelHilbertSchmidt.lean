import PAM4D.TorusBoundedIntegralKernel

/-! The L² norm of the spatial kernel controls the corresponding operator. -/

open Filter Function MeasureTheory Set
open scoped BigOperators ENNReal InnerProductSpace

noncomputable section

namespace PAM4D

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

theorem complexL2_integral_norm_sq {μ : Measure X} (f : Lp ℂ 2 μ) :
    (∫ x, ‖f x‖ ^ 2 ∂μ) = ‖f‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, Complex.ofReal_pow]
  calc
    _ = ⟪f, f⟫_ℂ := by
      rw [MeasureTheory.L2.inner_def]
      apply integral_congr_ae
      exact .of_forall fun x => by
        change ((‖f x‖ ^ 2 : ℝ) : ℂ) = ⟪f x, f x⟫_ℂ
        rw [Complex.ofReal_pow]
        exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (f x)).symm
    _ = _ := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) f

theorem boundedIntegralKernelOperator_hilbertSchmidt_bound {K : X × X → ℂ}
    (hK : Measurable K) {B : ℝ} (hB₀ : 0 ≤ B) (hB : ∀ z, ‖K z‖ ≤ B) :
    ‖boundedIntegralKernelOperator (μ := μ) hK hB₀ hB‖ ≤
      Real.sqrt (∫ z, ‖K z‖ ^ 2 ∂μ.prod μ) := by
  have hKsq : Integrable (fun z => ‖K z‖ ^ 2) (μ.prod μ) := by
    refine (memLp_two_iff_integrable_sq_norm hK.aestronglyMeasurable).mp ?_
    exact MemLp.of_bound hK.aestronglyMeasurable B (.of_forall hB)
  let T := boundedIntegralKernelOperator (μ := μ) hK hB₀ hB
  let J (x : X) := ∫ y, ‖K (x, y)‖ ^ 2 ∂μ
  have hJ (x : X) : 0 ≤ J x := integral_nonneg (fun _ => sq_nonneg _)
  have hJI : Integrable J μ := hKsq.integral_prod_left
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun f => ?_
  have hRow (x : X) : ‖boundedIntegralKernelFn μ K f x‖ ≤ Real.sqrt (J x) * ‖f‖ := by
    have hKx : MemLp (fun y => K (x, y)) 2 μ :=
      MemLp.of_bound (hK.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable B
        (.of_forall fun y => hB (x, y))
    have hTwo : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
    have hHolder : Real.HolderConjugate 2 2 := Real.holderConjugate_iff.mpr (by norm_num)
    have hKx' : MemLp (fun y => K (x, y)) (ENNReal.ofReal (2 : ℝ)) μ := by rw [hTwo]; exact hKx
    have hf' : MemLp f (ENNReal.ofReal (2 : ℝ)) μ := by rw [hTwo]; exact Lp.memLp f
    have h := integral_mul_norm_le_Lp_mul_Lq hHolder hKx' hf'
    have h' : (∫ y, ‖K (x,y)‖ * ‖f y‖ ∂μ) ≤ Real.sqrt (J x) * ‖f‖ := by
      have hPow (r : ℝ) : r ^ (2 : ℝ) = r ^ (2 : ℕ) := by
        rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
      simpa only [J, hPow, complexL2_integral_norm_sq, ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _)] using h
    exact (norm_integral_le_integral_norm _).trans
      (by simpa only [norm_mul] using h')
  have hTf : Integrable (fun x => ‖T f x‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (T f))).mp (Lp.memLp (T f))
  have hEst : ‖T f‖ ^ 2 ≤ (∫ z, ‖K z‖ ^ 2 ∂μ.prod μ) * ‖f‖ ^ 2 := by
    rw [← complexL2_integral_norm_sq, integral_prod _ hKsq, ← integral_mul_const]
    refine integral_mono_ae hTf (hJI.mul_const _) ?_
    filter_upwards [boundedIntegralKernelOperator_coe hK hB₀ hB f] with x hx
    rw [show T f x = boundedIntegralKernelFn μ K f x from hx]
    exact (pow_le_pow_left₀ (norm_nonneg _) (hRow x) 2).trans_eq (by
      rw [mul_pow, Real.sq_sqrt (hJ x)])
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))]
  exact hEst

theorem boundedIntegralKernelOperator_sub {K J : X × X → ℂ}
    (hK : Measurable K) (hJ : Measurable J)
    {B D : ℝ} (hB₀ : 0 ≤ B) (hD₀ : 0 ≤ D) (hB : ∀ z, ‖K z‖ ≤ B) (hD : ∀ z, ‖J z‖ ≤ D) :
    boundedIntegralKernelOperator (μ := μ) hK hB₀ hB - boundedIntegralKernelOperator hJ hD₀ hD =
      boundedIntegralKernelOperator (K := K - J) (hK.sub hJ) (add_nonneg hB₀ hD₀)
        (fun z => (norm_sub_le _ _).trans (add_le_add (hB z) (hD z))) := by
  let T := boundedIntegralKernelOperator (μ := μ) hK hB₀ hB
  let S := boundedIntegralKernelOperator (μ := μ) hJ hD₀ hD
  let hBJ (z : X × X) : ‖(K - J) z‖ ≤ B + D :=
    (norm_sub_le _ _).trans (add_le_add (hB z) (hD z))
  ext f : 1
  change T f - S f =
    boundedIntegralKernelOperator (K := K - J) (hK.sub hJ) (add_nonneg hB₀ hD₀) hBJ f
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (T f) (S f),
    boundedIntegralKernelOperator_coe hK hB₀ hB f, boundedIntegralKernelOperator_coe hJ hD₀ hD f,
    boundedIntegralKernelOperator_coe (hK.sub hJ) (add_nonneg hB₀ hD₀) hBJ f] with x hx h1 h2 h3
  rw [hx, h3]
  change T f x - S f x = _
  rw [show T f x = _ from h1, show S f x = _ from h2]
  simp only [boundedIntegralKernelFn, Pi.sub_apply, sub_mul, integral_sub
    (boundedIntegralKernel_slice hK hB f x) (boundedIntegralKernel_slice hJ hD f x)]

end PAM4D
