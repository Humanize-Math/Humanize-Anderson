import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.L2Space

/-! Pairing one coordinate of an `L²` product class with an `L²` test. -/

open Filter Function MeasureTheory
open scoped ENNReal InnerProductSpace

noncomputable section
namespace PAM4D

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]

theorem realL2_norm_sq_eq_integral {V : Type*} [MeasurableSpace V] {m : Measure V}
    (f : Lp ℝ 2 m) : ‖f‖^2 = ∫ z, (f z)^2 ∂m := by
  rw [← real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def]
  simp only [RCLike.inner_apply',RCLike.conj_to_real,pow_two]

private theorem productL2_slice (f : Lp ℝ 2 (μ.prod ν)) :
    ∀ᵐ x ∂μ, MemLp (fun y => f (x,y)) 2 ν := by
  have hSq := (Lp.memLp f).integrable_sq
  filter_upwards [hSq.prod_right_ae,(Lp.aestronglyMeasurable f).prodMk_left] with x hx hM
  exact (memLp_two_iff_integrable_sq hM).mpr hx

private def productL2Integral (q : Lp ℝ 2 ν) (f : Lp ℝ 2 (μ.prod ν)) (x : X) : ℝ :=
  ∫ y, q y * f (x,y) ∂ν

private theorem productL2Integral_bound (q : Lp ℝ 2 ν) (f : Lp ℝ 2 (μ.prod ν)) :
    ∀ᵐ x ∂μ, (productL2Integral q f x)^2 ≤ ‖q‖^2 * ∫ y, (f (x,y))^2 ∂ν := by
  filter_upwards [productL2_slice f] with x hx
  let F := hx.toLp (fun y => f (x,y))
  have hF : ⇑F =ᵐ[ν] fun y => f (x,y) := hx.coeFn_toLp
  have h : ⟪q,F⟫_ℝ = productL2Integral q f x := by
    rw [MeasureTheory.L2.inner_def,productL2Integral]
    exact integral_congr_ae (hF.mono fun y hy => by
      simp only [RCLike.inner_apply',RCLike.conj_to_real,hy,mul_comm])
  have hNorm : ‖⟪q,F⟫_ℝ‖ ≤ ‖q‖*‖F‖ := norm_inner_le_norm q F
  have hN := pow_le_pow_left₀ (norm_nonneg _) hNorm 2
  rw [h,Real.norm_eq_abs,sq_abs,mul_pow,realL2_norm_sq_eq_integral F] at hN
  refine hN.trans_eq (congrArg (‖q‖^2 * ·) ?_)
  exact integral_congr_ae (hF.mono (fun y hy => by simp only [hy]))

private theorem productL2Integral_memLp (q : Lp ℝ 2 ν) (f : Lp ℝ 2 (μ.prod ν)) :
    MemLp (productL2Integral q f) 2 μ := by
  have hM : AEStronglyMeasurable (productL2Integral q f) μ :=
    ((Lp.aestronglyMeasurable q).snd.mul (Lp.aestronglyMeasurable f)).integral_prod_right'
  apply (memLp_two_iff_integrable_sq hM).mpr
  refine (((Lp.memLp f).integrable_sq.integral_prod_left).const_mul (‖q‖^2)).mono'
    (hM.pow 2) ((productL2Integral_bound q f).mono fun x hx => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact hx

/-- Bounded Hilbert-space contraction in the second coordinate. -/
def productRealL2Marginal (q : Lp ℝ 2 ν) : Lp ℝ 2 (μ.prod ν) →L[ℝ] Lp ℝ 2 μ := by
  let M (f : Lp ℝ 2 (μ.prod ν)) := (productL2Integral_memLp q f).toLp (productL2Integral q f)
  have hM (f : Lp ℝ 2 (μ.prod ν)) : ⇑(M f) =ᵐ[μ] productL2Integral q f :=
    (productL2Integral_memLp q f).coeFn_toLp
  let T : Lp ℝ 2 (μ.prod ν) →ₗ[ℝ] Lp ℝ 2 μ :=
    { toFun := M
      map_add' := fun f g => Lp.ext (by
        filter_upwards [hM (f+g),hM f,hM g,Lp.coeFn_add (M f) (M g),
            Measure.ae_ae_eq_curry_of_prod (Lp.coeFn_add f g),productL2_slice f,productL2_slice g]
          with x h₀ h₁ h₂ h₃ h₄ hf hg
        rw [h₀,h₃]
        change productL2Integral q (f+g) x = M f x + M g x
        rw [h₁,h₂]
        unfold productL2Integral
        have hSum := integral_add ((Lp.memLp q).integrable_mul hf) ((Lp.memLp q).integrable_mul hg)
        refine (integral_congr_ae (h₄.mono fun y hy => ?_)).trans hSum
        change (f+g) (x,y) = f (x,y) + g (x,y) at hy
        change q y * (f+g) (x,y) = q y * f (x,y) + q y * g (x,y)
        rw [hy,mul_add])
      map_smul' := fun c f => Lp.ext (by
        filter_upwards [hM (c • f),hM f,Lp.coeFn_smul c (M f),Measure.ae_ae_eq_curry_of_prod (Lp.coeFn_smul c f)]
          with x h₀ h₁ h₂ h₃
        change M (c • f) x = (c • M f) x
        rw [h₀,h₂]
        change productL2Integral q (c • f) x = c * M f x
        rw [h₁]
        unfold productL2Integral
        rw [← integral_const_mul]
        exact integral_congr_ae (h₃.mono fun y hy => by
          change (c • f) (x,y) = c * f (x,y) at hy
          change q y * (c • f) (x,y) = c * (q y * f (x,y))
          rw [hy]
          ring)) }
  refine T.mkContinuous ‖q‖ fun f => le_of_sq_le_sq ?_ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  change ‖M f‖^2 ≤ (‖q‖*‖f‖)^2
  rw [mul_pow,realL2_norm_sq_eq_integral (M f),realL2_norm_sq_eq_integral f,
    integral_prod _ (Lp.memLp f).integrable_sq,← integral_const_mul]
  refine integral_mono_ae (Lp.memLp (M f)).integrable_sq
    (((Lp.memLp f).integrable_sq.integral_prod_left).const_mul _) ?_
  filter_upwards [hM f,productL2Integral_bound q f] with x hx hBound
  simpa only [hx] using hBound

theorem productRealL2Marginal_coe (q : Lp ℝ 2 ν) (f : Lp ℝ 2 (μ.prod ν)) :
    ⇑(productRealL2Marginal q f) =ᵐ[μ] fun x => ∫ y, q y * f (x,y) ∂ν :=
  (productL2Integral_memLp q f).coeFn_toLp

theorem productRealL2Marginal_integrable_ae (q : Lp ℝ 2 ν) (f : Lp ℝ 2 (μ.prod ν)) :
    ∀ᵐ x ∂μ, Integrable (fun y => q y * f (x,y)) ν :=
  (productL2_slice f).mono fun _ h => (Lp.memLp q).integrable_mul h

end PAM4D
