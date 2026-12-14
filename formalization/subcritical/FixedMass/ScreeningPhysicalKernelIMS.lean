import FixedMass.ScreeningPhysicalIMS
import PAM4D.BoundedKernelIntegral

/-! Weighted kernel criterion for the nonlocal part of the screening IMS error. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ComplexConjugate ContDiff ContinuousMap ENNReal InnerProductSpace FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 600000

theorem complexTorusKernelPair_integrable {K : UnitTorus × UnitTorus → ℂ}
    (hK : Measurable K) {B : ℝ} (hB : ∀ z, ‖K z‖ ≤ B) (u v : UnitTorusL2) :
    Integrable (fun z : UnitTorus × UnitTorus => conj (u z.1) * K z * v z.2)
      ((volume : Measure UnitTorus).prod volume) := by
  have hu : Measurable (u : UnitTorus → ℂ) := (Lp.stronglyMeasurable u).measurable
  have hv : Measurable (v : UnitTorus → ℂ) := (Lp.stronglyMeasurable v).measurable
  have hC : Measurable (fun z : UnitTorus × UnitTorus => conj (u z.1)) :=
    Complex.continuous_conj.measurable.comp (hu.comp measurable_fst)
  have hF := (hC.mul hK).mul (hv.comp measurable_snd)
  have huI : Integrable u := (Lp.memLp u).integrable (by norm_num)
  have hvI : Integrable v := (Lp.memLp v).integrable (by norm_num)
  refine ((huI.norm.mul_const B).mul_prod hvI.norm).mono' hF.aestronglyMeasurable (.of_forall fun z => ?_)
  simp only [norm_mul, Complex.norm_conj]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hB z) (norm_nonneg _)) (norm_nonneg _)

/-- The free-correction defect pairs with precisely the squared cutoff
differences multiplying its integral kernel. -/
theorem screeningCorrectionDefect_inner_kernel {J : Type*} (s : Finset J) (χ : J → C(UnitTorus, ℂ))
    (hReal : ∀ j x, conj (χ j x) = χ j x) (hPart : ∀ x : UnitTorus, ∑ j ∈ s, χ j x ^ 2 = 1)
    {K : UnitTorus × UnitTorus → ℂ} (hK : Measurable K) {B : ℝ} (hB₀ : 0 ≤ B)
    (hB : ∀ z, ‖K z‖ ≤ B) (u : UnitTorusL2) :
    let L : UnitTorusOperator := boundedIntegralKernelOperator hK hB₀ hB
    ⟪u,screeningCorrectionDefect s χ L u⟫_ℂ =
      ∫ z : UnitTorus × UnitTorus, conj (u z.1) * K z * u z.2 *
        (-(1 / 2 : ℂ) * ∑ j ∈ s, (χ j z.1 - χ j z.2) ^ 2) ∂((volume : Measure UnitTorus).prod volume) := by
  let μ : Measure (UnitTorus × UnitTorus) := (volume : Measure UnitTorus).prod volume
  let L : UnitTorusOperator := boundedIntegralKernelOperator hK hB₀ hB
  let F (z : UnitTorus × UnitTorus) := conj (u z.1) * K z * u z.2
  let M (j : J) := torusMultiplication (χ j) u
  let G (j : J) (z : UnitTorus × UnitTorus) := conj (M j z.1) * K z * M j z.2
  have hGi (j : J) : Integrable (G j) μ := complexTorusKernelPair_integrable hK hB (M j) (M j)
  have hFi : Integrable F μ := complexTorusKernelPair_integrable hK hB u u
  have hGi_eq (j : J) : G j =ᵐ[μ] fun z => F z * (χ j z.1 * χ j z.2) := by
    have hLeft : ∀ᵐ z : UnitTorus × UnitTorus ∂μ, M j z.1 = χ j z.1 * u z.1 :=
      Measure.quasiMeasurePreserving_fst.ae (torusMultiplication_coe (χ j) u)
    have hRight : ∀ᵐ z : UnitTorus × UnitTorus ∂μ, M j z.2 = χ j z.2 * u z.2 :=
      Measure.quasiMeasurePreserving_snd.ae (torusMultiplication_coe (χ j) u)
    filter_upwards [hLeft, hRight] with z h1 h2
    change conj (M j z.1) * K z * M j z.2 = _
    rw [show M j z.1 = χ j z.1 * u z.1 from h1,
      show M j z.2 = χ j z.2 * u z.2 from h2, map_mul, hReal]
    dsimp only [F]
    ring
  have hLoc (j : J) : ⟪u,torusMultiplication (χ j) (L (M j))⟫_ℂ = ∫ z, G j z ∂μ := by
    rw [torusMultiplication_symmetric _ (hReal j)]
    exact boundedIntegralKernelOperator_inner hK hB₀ hB (M j) (M j)
  change ⟪u,screeningCorrectionDefect s χ L u⟫_ℂ = _
  simp only [screeningCorrectionDefect, ContinuousLinearMap.sub_apply, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.mul_apply, inner_sub_right, inner_sum]
  change (∑ j ∈ s, ⟪u,torusMultiplication (χ j) (L (M j))⟫_ℂ) - ⟪u,L u⟫_ℂ = _
  simp_rw [hLoc, show ⟪u,L u⟫_ℂ = ∫ z, F z ∂μ from boundedIntegralKernelOperator_inner hK hB₀ hB u u]
  rw [← integral_finset_sum s (fun j _ => hGi j), ← integral_sub (integrable_finset_sum _ (fun j _ => hGi j)) hFi]
  apply integral_congr_ae
  have hAll := (eventually_all_finite s.finite_toSet).2 (fun j _ => hGi_eq j)
  filter_upwards [hAll] with z hz
  change (∑ j ∈ s, G j z) - F z = _
  rw [Finset.sum_congr rfl (fun j hj => hz j hj), ← Finset.mul_sum, ← mul_sub_one]
  congr 1
  have hX : ∑ j ∈ s, χ j z.1 * χ j z.1 = 1 := by simpa only [pow_two] using hPart z.1
  have hY : ∑ j ∈ s, χ j z.2 * χ j z.2 = 1 := by simpa only [pow_two] using hPart z.2
  have hSum : (∑ j ∈ s, (χ j z.1 - χ j z.2) ^ 2) =
    (∑ j ∈ s, χ j z.1 * χ j z.1) - 2 * (∑ j ∈ s, χ j z.1 * χ j z.2) +
    (∑ j ∈ s, χ j z.2 * χ j z.2) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [hSum, hX, hY]
  ring

theorem weightedTorusKernel_square_integrable {Q : UnitTorus × UnitTorus → ℝ}
    (hQ : Measurable Q) {D : ℝ} (hD : ∀ z, ‖Q z‖ ≤ D) (u : UnitTorusL2) :
    Integrable (fun z : UnitTorus × UnitTorus => Q z * ‖u z.1‖ ^ 2)
      ((volume : Measure UnitTorus).prod volume) ∧
    Integrable (fun z : UnitTorus × UnitTorus => Q z * ‖u z.2‖ ^ 2)
      ((volume : Measure UnitTorus).prod volume) := by
  let μ : Measure UnitTorus := volume
  have hu : Integrable (fun x : UnitTorus => ‖u x‖ ^ 2) μ := (Lp.memLp u).integrable_norm_pow (p := 2) (by decide)
  have hM : Measurable (fun x : UnitTorus => ‖u x‖ ^ 2) := ((Lp.stronglyMeasurable u).measurable.norm).pow_const 2
  have h₁ : Integrable (fun x : UnitTorus => D * ‖u x‖ ^ 2) μ := hu.const_mul D
  have hVol : μ Set.univ = 1 := by
    change (volume : Measure UnitTorus) Set.univ = 1
    rw [torusVolume4]
    norm_num
  have hMapF : Measure.map (Prod.fst : UnitTorus × UnitTorus → UnitTorus) (μ.prod μ) = μ := by
    rw [Measure.map_fst_prod, hVol, one_smul]
  have hMapS : Measure.map (Prod.snd : UnitTorus × UnitTorus → UnitTorus) (μ.prod μ) = μ := by
    rw [Measure.map_snd_prod, hVol, one_smul]
  have hF : Integrable (fun z : UnitTorus × UnitTorus => D * ‖u z.1‖ ^ 2) (μ.prod μ) := by
    rw [← hMapF] at h₁
    exact h₁.comp_measurable measurable_fst
  have hS : Integrable (fun z : UnitTorus × UnitTorus => D * ‖u z.2‖ ^ 2) (μ.prod μ) := by
    rw [← hMapS] at h₁
    exact h₁.comp_measurable measurable_snd
  constructor
  · refine hF.mono' (hQ.mul (hM.comp measurable_fst)).aestronglyMeasurable (.of_forall fun z => ?_)
    rw [norm_mul, Real.norm_of_nonneg (sq_nonneg ‖u z.1‖)]
    exact mul_le_mul_of_nonneg_right (hD z) (sq_nonneg _)
  · refine hS.mono' (hQ.mul (hM.comp measurable_snd)).aestronglyMeasurable (.of_forall fun z => ?_)
    rw [norm_mul, Real.norm_of_nonneg (sq_nonneg ‖u z.2‖)]
    exact mul_le_mul_of_nonneg_right (hD z) (sq_nonneg _)

/-- A bound on the row and column second moments of the kernel gives
the corresponding quadratic-form bound on the physical IMS defect. -/
theorem norm_screeningCorrectionDefect_inner_le_of_kernel_moment {J : Type*}
    (s : Finset J) (χ : J → C(UnitTorus, ℂ))
    (hReal : ∀ j x, conj (χ j x) = χ j x) (hPart : ∀ x : UnitTorus, ∑ j ∈ s, χ j x ^ 2 = 1)
    {K : UnitTorus × UnitTorus → ℂ} (hK : Measurable K) {B : ℝ} (hB₀ : 0 ≤ B) (hB : ∀ z, ‖K z‖ ≤ B)
    {D C M : ℝ} (hC : 0 ≤ C) (hBnd : ∀ z : UnitTorus × UnitTorus, ‖K z‖ * dist z.1 z.2 ^ 2 ≤ D)
    (hRow : ∀ x : UnitTorus, (∫ y : UnitTorus, ‖K (x,y)‖ * dist x y ^ 2) ≤ M)
    (hCol : ∀ y : UnitTorus, (∫ x : UnitTorus, ‖K (x,y)‖ * dist x y ^ 2) ≤ M)
    (hDiff : ∀ x y : UnitTorus, (∑ j ∈ s, ‖χ j x - χ j y‖ ^ 2) ≤ C * dist x y ^ 2)
    (u : UnitTorusL2) :
    let L : UnitTorusOperator := boundedIntegralKernelOperator hK hB₀ hB
    ‖⟪u,screeningCorrectionDefect s χ L u⟫_ℂ‖ ≤ (C * M / 2) * ‖u‖ ^ 2 := by
  let μ : Measure UnitTorus := volume
  let Q (z : UnitTorus × UnitTorus) := ‖K z‖ * dist z.1 z.2 ^ 2
  have hQ : Measurable Q := hK.norm.mul (continuous_dist.measurable.pow_const 2)
  have hQ₀ (z : UnitTorus × UnitTorus) : 0 ≤ Q z := mul_nonneg (norm_nonneg _) (sq_nonneg _)
  have ⟨hLeft, hRight⟩ := weightedTorusKernel_square_integrable hQ
    (fun z => by rw [Real.norm_of_nonneg (hQ₀ z)]; exact hBnd z) u
  dsimp only
  rw [screeningCorrectionDefect_inner_kernel s χ hReal hPart hK hB₀ hB u]
  refine (norm_integral_le_integral_norm _).trans ?_
  let f (z : UnitTorus × UnitTorus) : ℂ := conj (u z.1) * K z * u z.2 *
    (-(1 / 2 : ℂ) * ∑ j ∈ s, (χ j z.1 - χ j z.2) ^ 2)
  let g (z : UnitTorus × UnitTorus) : ℝ := (C / 4) *
    (Q z * ‖u z.1‖ ^ 2 + Q z * ‖u z.2‖ ^ 2)
  have hDom (z : UnitTorus × UnitTorus) : ‖f z‖ ≤ g z := by
    have hCoef : ‖(-(1 / 2 : ℂ)) * ∑ j ∈ s, (χ j z.1 - χ j z.2) ^ 2‖ ≤ (C / 2) * dist z.1 z.2 ^ 2 := by
      rw [norm_mul, norm_neg, norm_div, norm_one, Complex.norm_ofNat]
      calc
        _ ≤ (1 / 2) * ∑ j ∈ s, ‖χ j z.1 - χ j z.2‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact (norm_sum_le s (fun j => (χ j z.1 - χ j z.2) ^ 2)).trans_eq
            (Finset.sum_congr rfl (fun j _ => Complex.norm_pow _ 2))
        _ ≤ (1 / 2) * (C * dist z.1 z.2 ^ 2) := mul_le_mul_of_nonneg_left (hDiff z.1 z.2) (by norm_num)
        _ = _ := by ring
    have hPair : ‖u z.1‖ * ‖u z.2‖ ≤ (‖u z.1‖ ^ 2 + ‖u z.2‖ ^ 2) / 2 := by nlinarith [sq_nonneg (‖u z.1‖ - ‖u z.2‖)]
    calc
      _ ≤ ‖u z.1‖ * ‖K z‖ * ‖u z.2‖ * ((C / 2) * dist z.1 z.2 ^ 2) := by
        simp only [f, norm_mul, Complex.norm_conj]
        exact mul_le_mul_of_nonneg_left (by simpa only [norm_mul] using hCoef) (by positivity)
      _ = ((C / 2) * Q z) * (‖u z.1‖ * ‖u z.2‖) := by dsimp only [Q]; ring
      _ ≤ ((C / 2) * Q z) * ((‖u z.1‖ ^ 2 + ‖u z.2‖ ^ 2) / 2) :=
        mul_le_mul_of_nonneg_left hPair (mul_nonneg (div_nonneg hC (by norm_num)) (hQ₀ z))
      _ = _ := by dsimp only [g]; ring
  have hG : Integrable g (μ.prod μ) := (hLeft.add hRight).const_mul _
  have hf : Integrable f (μ.prod μ) := by
    have hu : Measurable (u : UnitTorus → ℂ) := (Lp.stronglyMeasurable u).measurable
    have hF : Measurable f := by
      refine (((Complex.continuous_conj.measurable.comp (hu.comp measurable_fst)).mul hK).mul
        (hu.comp measurable_snd)).mul (measurable_const.mul ?_)
      exact Finset.measurable_sum _ fun j _ => (((χ j).continuous.measurable.comp measurable_fst).sub
        ((χ j).continuous.measurable.comp measurable_snd)).pow_const 2
    exact hG.mono' hF.aestronglyMeasurable (.of_forall hDom)
  refine (integral_mono hf.norm hG hDom).trans ?_
  have hUI : Integrable (fun x : UnitTorus => ‖u x‖ ^ 2) μ := (Lp.memLp u).integrable_norm_pow (p := 2) (by decide)
  have hI₁ : (∫ z, Q z * ‖u z.1‖ ^ 2 ∂(μ.prod μ)) ≤ M * ‖u‖ ^ 2 := by
    rw [integral_prod _ hLeft, ← complexL2_integral_norm_sq, ← integral_const_mul]
    refine integral_mono hLeft.integral_prod_left (hUI.const_mul M) fun x => ?_
    change (∫ y : UnitTorus, Q (x,y) * ‖u x‖ ^ 2 ∂μ) ≤ M * ‖u x‖ ^ 2
    rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right (hRow x) (sq_nonneg _)
  have hI₂ : (∫ z, Q z * ‖u z.2‖ ^ 2 ∂(μ.prod μ)) ≤ M * ‖u‖ ^ 2 := by
    rw [integral_prod_symm _ hRight, ← complexL2_integral_norm_sq, ← integral_const_mul]
    refine integral_mono hRight.integral_prod_right (hUI.const_mul M) fun y => ?_
    change (∫ x : UnitTorus, Q (x,y) * ‖u y‖ ^ 2 ∂μ) ≤ M * ‖u y‖ ^ 2
    rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right (hCol y) (sq_nonneg _)
  rw [show (∫ z, g z ∂(μ.prod μ)) = (C / 4) *
    ((∫ z, Q z * ‖u z.1‖ ^ 2 ∂(μ.prod μ)) + (∫ z, Q z * ‖u z.2‖ ^ 2 ∂(μ.prod μ))) from by
    rw [← integral_add hLeft hRight, ← integral_const_mul]]
  refine (mul_le_mul_of_nonneg_left (add_le_add hI₁ hI₂) (div_nonneg hC (by norm_num))).trans_eq ?_
  ring

end FixedMass
