import FixedMass.RareBesselLp
import FixedMass.RareBesselTestCutoff
import FixedMass.RareWeakTestOrder
import FixedMass.RareExactKato

/-! The distributional Kato inequality yields the almost everywhere
comparison with the actual positive Bessel convolution. -/

open ContinuousLinearMap Filter Function MeasureTheory PAM4D Set TopologicalSpace
open scoped BigOperators Convolution ContDiff ENNReal Topology

noncomputable section
namespace FixedMass

set_option maxHeartbeats 650000
set_option maxRecDepth 3000

private theorem rareBesselConvolution_test_duality
    {F g : Coordinates 4 → ℝ} (hF : AEStronglyMeasurable F volume) (hg : Measurable g)
    {C : ℝ} (hGB : ∀ x, ‖g x‖ ≤ C)
    (hMixed : Integrable (fun y => ‖F y‖*rareBesselConvolution (fun x => ‖g x‖) y)) :
    (∫ x,rareBesselConvolution F x*g x) = ∫ y,F y*rareBesselConvolution g y := by
  let F₀ := hF.mk F
  have hM : Measurable F₀ := hF.stronglyMeasurable_mk.measurable
  have h₀ := hF.ae_eq_mk
  rw [rareBesselConvolution_congr h₀]
  have hEq : (∫ y,F y*rareBesselConvolution g y) = ∫ y,F₀ y*rareBesselConvolution g y :=
    integral_congr_ae (h₀.mono fun y hy => congrArg (· * rareBesselConvolution g y) hy)
  rw [hEq]
  let K (x y : Coordinates 4) := rareBesselKernel (x-y)
  let Q (x y : Coordinates 4) := K x y*F₀ y*g x
  have hEven (x y : Coordinates 4) : K x y = K y x := by
    change rareBesselKernel (x-y) = rareBesselKernel (y-x)
    rw [← neg_sub x y,rareBesselKernel_even]
  have hQa : Measurable (Function.uncurry Q) :=
    ((measurable_rareBesselKernel.comp (measurable_fst.sub measurable_snd)).mul
      (hM.comp measurable_snd)).mul (hg.comp measurable_fst)
  have hQ : Integrable (Function.uncurry Q) ((volume : Measure (Coordinates 4)).prod volume) := by
    refine (integrable_prod_iff' hQa.aestronglyMeasurable).2 ⟨.of_forall fun y => ?_,?_⟩
    · refine ((rareBesselConvolution_integrable_row_of_bounded hg.aestronglyMeasurable hGB y).mul_const (F₀ y)).congr
        (.of_forall fun x => ?_)
      change K y x*g x*F₀ y = K x y*F₀ y*g x
      rw [hEven x y]
      ring
    · refine hMixed.congr ?_
      filter_upwards [h₀] with y hy
      change ‖F y‖*rareBesselConvolution (fun x => ‖g x‖) y = ∫ x,‖Q x y‖
      rw [hy,rareBesselConvolution,← integral_const_mul]
      apply integral_congr_ae
      refine .of_forall fun x => ?_
      change ‖F₀ y‖*(K y x*‖g x‖) = ‖K x y*F₀ y*g x‖
      rw [norm_mul,norm_mul,show ‖K x y‖ = K x y from Real.norm_of_nonneg (rareBesselKernel_nonneg _),hEven x y]
      ring
  calc
    (∫ x,rareBesselConvolution F₀ x*g x) = ∫ x,∫ y,Q x y := by
      apply integral_congr_ae
      exact .of_forall fun x => (integral_mul_const _ _).symm
    _ = ∫ y,∫ x,Q x y := integral_integral_swap hQ
    _ = ∫ y,F₀ y*rareBesselConvolution g y := by
      apply integral_congr_ae
      refine .of_forall fun y => ?_
      change (∫ x,Q x y) = F₀ y*(∫ x,rareBesselKernel (y-x)*g x)
      rw [← integral_const_mul]
      apply integral_congr_ae
      refine .of_forall fun x => ?_
      change K x y*F₀ y*g x = F₀ y*(K y x*g x)
      rw [hEven x y]
      ring

private theorem rareBesselConvolution_compact_test_pairing_one
    {F : Coordinates 4 → ℝ} (hF : Integrable F) (k : RareWeakPDETest) :
    (∫ x,rareBesselConvolution F x*k.value x) = ∫ y,F y*rareBesselConvolution k.value y := by
  obtain ⟨C,hC,hK⟩ := exists_rareWeakPDETest_bound k
  refine rareBesselConvolution_test_duality hF.aestronglyMeasurable k.smooth.continuous.measurable hK ?_
  have hB := rareBesselConvolution_integrable (k.smooth.continuous.integrable_of_hasCompactSupport k.compact).norm
  refine (hF.norm.mul_const C).mono' (hF.aestronglyMeasurable.norm.mul hB.aestronglyMeasurable)
    (.of_forall fun y => ?_)
  rw [norm_mul,Real.norm_of_nonneg (norm_nonneg _)]
  exact mul_le_mul_of_nonneg_left (rareBesselConvolution_bound (fun x => by simpa using hK x) y) (norm_nonneg _)

theorem rareBesselConvolution_compact_test_pairing_two
    {F : Coordinates 4 → ℝ} (hF : MemLp F 2 volume) (k : RareWeakPDETest) :
    (∫ x,rareBesselConvolution F x*k.value x) = ∫ y,F y*rareBesselConvolution k.value y := by
  obtain ⟨C,_,hK⟩ := exists_rareWeakPDETest_bound k
  refine rareBesselConvolution_test_duality hF.aestronglyMeasurable k.smooth.continuous.measurable hK ?_
  exact hF.norm.integrable_mul (rareBesselConvolution_test_memLp_two k.smooth.continuous.norm k.compact.norm)

theorem ae_le_rareBessel_of_weak_inequality
    {u F₂ F₁ : Coordinates 4 → ℝ}
    (hu : MemLp u 2 volume) (hF₂ : MemLp F₂ 2 volume) (hF₁ : Integrable F₁)
    (hWeak : ∀ k : RareWeakPDETest, (∀ x, 0 ≤ k.value x) →
      (∫ x,u x*k.value x)+(∫ x,u x*k.negativeLaplacian x) ≤
        (∫ x,F₂ x*k.value x)+(∫ x,F₁ x*k.value x)) :
    u ≤ᵐ[(volume : Measure (Coordinates 4))]
      (fun x => rareBesselConvolution F₂ x+rareBesselConvolution F₁ x) := by
  have h₂ := rareBesselConvolution_memLp_two hF₂
  have h₁ := rareBesselConvolution_integrable hF₁
  apply ae_le_of_rareWeakTests (hu.locallyIntegrable (by norm_num))
    ((h₂.locallyIntegrable (by norm_num)).add h₁.locallyIntegrable)
  intro k hk
  let g := rareBesselConvolution k.value
  obtain ⟨C,_,hK⟩ := exists_rareWeakPDETest_bound k
  have hg := rareBesselConvolution_contDiff k.smooth k.compact
  have hg0 := rareBesselConvolution_nonneg hk
  have hg2 := rareBesselConvolution_test_memLp_two k.smooth.continuous k.compact
  have hgB := rareBesselConvolution_bound hK
  have hg1 (i : Fin 4) : MemLp (rareDirectionalDerivative (Pi.single i 1) g) 2 volume := by
    rw [show g = rareBesselConvolution k.value from rfl,rareDirectionalDerivative_rareBesselConvolution k.smooth k.compact]
    exact rareBesselConvolution_test_memLp_two (rareDirectionalDerivative_contDiff k.smooth _).continuous
      (k.compact.fderiv_apply (𝕜 := ℝ) _)
  have hgΔ : MemLp (rareStrongNegLaplacian g) 2 volume := by
    rw [show g = rareBesselConvolution k.value from rfl,rareStrongNegLaplacian_rareBesselConvolution k.smooth k.compact,
      rareStrongNegLaplacian_eq_test k]
    exact rareBesselConvolution_test_memLp_two k.continuous_negativeLaplacian k.hasCompactSupport_negativeLaplacian
  have hTest := rareBessel_weak_inequality_of_bounded_test hu hF₂ hF₁ hWeak hg hg0 hg2 hgB hg1 hgΔ
  have hk2 : MemLp k.value 2 volume := k.smooth.continuous.memLp_of_hasCompactSupport k.compact
  have hK₁ : Integrable (fun x => rareBesselConvolution F₁ x*k.value x) :=
    (h₁.norm.mul_const C).mono' (h₁.aestronglyMeasurable.mul k.smooth.continuous.aestronglyMeasurable)
      (.of_forall fun x => (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_left (hK x) (norm_nonneg _)))
  have hL : (∫ x,u x*k.value x) = (∫ x,u x*g x)+(∫ x,u x*rareStrongNegLaplacian g x) := by
    have hUg : Integrable (fun x => u x*g x) := hu.integrable_mul hg2
    have hUΔ : Integrable (fun x => u x*rareStrongNegLaplacian g x) := hu.integrable_mul hgΔ
    rw [← integral_add hUg hUΔ]
    apply integral_congr_ae
    refine .of_forall fun x => ?_
    change u x*k.value x = u x*g x+u x*rareStrongNegLaplacian g x
    rw [← mul_add,rareBesselConvolution_test_resolves k x]
  have hK₂ : Integrable (fun x => rareBesselConvolution F₂ x*k.value x) := h₂.integrable_mul hk2
  change (∫ x,u x*k.value x) ≤
    ∫ x,(rareBesselConvolution F₂ x+rareBesselConvolution F₁ x)*k.value x
  simp_rw [hL,add_mul,integral_add hK₂ hK₁,
    rareBesselConvolution_compact_test_pairing_two hF₂ k,rareBesselConvolution_compact_test_pairing_one hF₁ k]
  exact hTest

theorem rareKatoBessel_order_of_weakEquation
    (u F : EuclideanRealL2) (h B : Coordinates 4 → ℝ) (hh : MemLp h 2 volume)
    {μ : ℝ} (hμ : 0 ≤ μ) (hB : ∀ᵐ x ∂(volume : Measure (Coordinates 4)), 0 ≤ B x)
    (hBu : Integrable (fun x => B x*u x))
    (hEq : hasWeakNegativeLaplacian4 u (fun x => F x+rareFormFirstSource h B μ u x)) :
    (fun x => |u x|) ≤ᵐ[(volume : Measure (Coordinates 4))]
      (fun x => rareBesselConvolution (fun y => |F y|+|u y|) x+
        rareBesselConvolution (fun y => |h y| * |u y|) x) := by
  have hu : MemLp (fun x => |u x|) 2 volume := by
    simpa only [Real.norm_eq_abs] using (Lp.memLp u).norm
  have hF : MemLp (fun x => |F x|) 2 volume := by simpa only [Real.norm_eq_abs] using (Lp.memLp F).norm
  have hH : MemLp (fun x => |h x|) 2 volume := by simpa only [Real.norm_eq_abs] using hh.norm
  have hF₂ : MemLp (fun x => |F x|+|u x|) 2 volume := hF.add hu
  refine ae_le_rareBessel_of_weak_inequality hu hF₂ (hH.integrable_mul hu) ?_
  intro k hk
  have hLe := rareKato_weak_of_weakEquation u F h B hh hμ hB hBu hEq k hk
  have hk2 : MemLp k.value 2 volume := k.smooth.continuous.memLp_of_hasCompactSupport k.compact
  have hHk := integrable_mul_rareWeakPDETest k (hH.integrable_mul hu)
  have hU := hu.integrable_mul hk2
  have hF' := hF.integrable_mul hk2
  change Integrable (fun x => |u x| * k.value x) at hU
  change Integrable (fun x => |F x| * k.value x) at hF'
  change Integrable (fun x => |h x| * |u x| * k.value x) at hHk
  simp_rw [add_mul,integral_add hF' hHk] at hLe
  simp_rw [add_mul,integral_add hF' hU]
  linarith only [hLe]

end FixedMass
