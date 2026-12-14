import FixedMass.ScreeningCorrectionKernel
import FixedMass.PhysicalInverseLocalForm
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Weighted estimates for the physical screened inverse, v9, §2.3. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ComplexConjugate ContDiff ContinuousMap ENNReal InnerProductSpace FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem exponent_square_difference (a b : ℝ) :
    (Real.exp a - Real.exp b) ^ 2 =
      (2 * (Real.cosh (a - b) - 1)) * (Real.exp a * Real.exp b) := by
  rw [Real.cosh_eq, Real.exp_sub, neg_sub, Real.exp_sub]
  field_simp [Real.exp_ne_zero]
  ring

def unitTorusExponentialWeight (ψ : C(UnitTorus, ℝ)) : C(UnitTorus, ℂ) :=
  ⟨fun x ↦ (Real.exp (ψ x) : ℂ), Complex.continuous_ofReal.comp (Real.continuous_exp.comp ψ.continuous)⟩

def kernelDoubleCommutator (L M : UnitTorusOperator) (u : UnitTorusL2) : UnitTorusL2 :=
  L (M (M u)) - (M (L (M u)) + M (L (M u))) + M (M (L u))

set_option maxHeartbeats 650000 in
theorem inner_kernelDoubleCommutator_exp (ψ : C(UnitTorus, ℝ))
    {K : UnitTorus × UnitTorus → ℂ} (hK : Measurable K) {B : ℝ} (hB₀ : 0 ≤ B)
    (hB : ∀ z, ‖K z‖ ≤ B) (u : UnitTorusL2) :
    let L : UnitTorusOperator := boundedIntegralKernelOperator hK hB₀ hB
    let M := torusMultiplication (unitTorusExponentialWeight ψ)
    let w := M u
    ⟪u, kernelDoubleCommutator L M u⟫_ℂ =
      ∫ z : UnitTorus × UnitTorus, conj (w z.1) * K z * w z.2 *
        (2 * ((Real.cosh (ψ z.1 - ψ z.2) : ℝ) - 1) : ℝ)
        ∂((volume : Measure UnitTorus).prod volume) := by
  intro L M w
  let μ : Measure (UnitTorus × UnitTorus) := (volume : Measure UnitTorus).prod volume
  let W (v q : UnitTorusL2) (z : UnitTorus × UnitTorus) := conj (v z.1) * K z * q z.2
  have hInt (v q : UnitTorusL2) : Integrable (W v q) μ := complexTorusKernelPair_integrable hK hB v q
  have hPair (v q : UnitTorusL2) : ⟪v, L q⟫_ℂ = ∫ z, W v q z ∂μ :=
    boundedIntegralKernelOperator_inner hK hB₀ hB q v
  have hM : ∀ v q : UnitTorusL2, ⟪v, M q⟫_ℂ = ⟪M v, q⟫_ℂ :=
    torusMultiplication_symmetric (unitTorusExponentialWeight ψ) (fun x ↦ Complex.conj_ofReal (Real.exp (ψ x)))
  simp only [kernelDoubleCommutator, inner_add_right, inner_sub_right, hM, hPair]
  have hSum : (∫ z, (W u (M w) - (W w w + W w w) + W (M w) u) z ∂μ) =
      (∫ z, W u (M w) z ∂μ) - ((∫ z, W w w z ∂μ) + (∫ z, W w w z ∂μ)) +
        (∫ z, W (M w) u z ∂μ) := by
    have hMid : (∫ z, (W w w + W w w) z ∂μ) = (∫ z, W w w z ∂μ) + ∫ z, W w w z ∂μ :=
      integral_add (hInt w w) (hInt w w)
    calc
      _ = (∫ z, (W u (M w) - (W w w + W w w)) z ∂μ) + ∫ z, W (M w) u z ∂μ :=
        integral_add ((hInt u (M w)).sub ((hInt w w).add (hInt w w))) (hInt (M w) u)
      _ = (∫ z, W u (M w) z ∂μ) - (∫ z, (W w w + W w w) z ∂μ) + ∫ z, W (M w) u z ∂μ :=
        congrArg (· + (∫ z, W (M w) u z ∂μ)) (integral_sub (hInt u (M w)) ((hInt w w).add (hInt w w)))
      _ = _ := by rw [hMid]
  rw [← hSum]
  apply integral_congr_ae
  have hPoint (v : UnitTorusL2) : ⇑(M v) =ᵐ[(volume : Measure UnitTorus)]
      fun x ↦ (Real.exp (ψ x) : ℂ) * v x := torusMultiplication_coe _ v
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (hPoint u),
    Measure.quasiMeasurePreserving_snd.ae (hPoint u),
    Measure.quasiMeasurePreserving_fst.ae (hPoint w),
    Measure.quasiMeasurePreserving_snd.ae (hPoint w)] with z h₁ h₂ h₃ h₄
  change w z.1 = (Real.exp (ψ z.1) : ℂ) * u z.1 at h₁
  change w z.2 = (Real.exp (ψ z.2) : ℂ) * u z.2 at h₂
  change M w z.1 = (Real.exp (ψ z.1) : ℂ) * w z.1 at h₃
  change M w z.2 = (Real.exp (ψ z.2) : ℂ) * w z.2 at h₄
  change W u (M w) z - (W w w z + W w w z) + W (M w) u z = _
  simp only [W, h₃, h₄, h₁, h₂, map_mul, Complex.conj_ofReal]
  have hExp := congrArg Complex.ofReal (exponent_square_difference (ψ z.1) (ψ z.2))
  push_cast at hExp ⊢
  linear_combination (conj (u z.1) * K z * u z.2) * hExp

def exponentialKernelMoment (K : UnitTorus × UnitTorus → ℂ) (ψ : C(UnitTorus, ℝ))
    (z : UnitTorus × UnitTorus) : ℝ := ‖K z‖ * (Real.cosh (ψ z.1 - ψ z.2) - 1)

set_option maxHeartbeats 650000 in
theorem re_kernelDoubleCommutator_le_exponentialMoment (ψ : C(UnitTorus, ℝ))
    {K : UnitTorus × UnitTorus → ℂ} (hK : Measurable K) {B : ℝ} (hB₀ : 0 ≤ B)
    (hB : ∀ z, ‖K z‖ ≤ B) {D E : ℝ}
    (hD : ∀ z, exponentialKernelMoment K ψ z ≤ D)
    (hRow : ∀ x, (∫ y : UnitTorus, exponentialKernelMoment K ψ (x, y)) ≤ E)
    (hCol : ∀ y, (∫ x : UnitTorus, exponentialKernelMoment K ψ (x, y)) ≤ E)
    (u : UnitTorusL2) :
    let L : UnitTorusOperator := boundedIntegralKernelOperator hK hB₀ hB
    let M := torusMultiplication (unitTorusExponentialWeight ψ);
    -(⟪u, kernelDoubleCommutator L M u⟫_ℂ).re / 2 ≤ E * ‖M u‖ ^ 2 := by
  intro L M
  let μ : Measure UnitTorus := volume
  let w := M u
  let H (z : UnitTorus × UnitTorus) := Real.cosh (ψ z.1 - ψ z.2) - 1
  let Q := exponentialKernelMoment K ψ
  have hH (z : UnitTorus × UnitTorus) : 0 ≤ H z := by
    apply sub_nonneg.mpr
    have h := Real.cosh_le_cosh.mpr (show |(0 : ℝ)| ≤ |ψ z.1 - ψ z.2| by
      rw [abs_zero]; exact abs_nonneg _)
    simpa only [Real.cosh_zero] using h
  have hQ (z : UnitTorus × UnitTorus) : 0 ≤ Q z := mul_nonneg (norm_nonneg _) (hH z)
  have hHm : Measurable H := ((Real.continuous_cosh.comp ((ψ.continuous.comp continuous_fst).sub
    (ψ.continuous.comp continuous_snd))).sub continuous_const).measurable
  have hQm : Measurable Q := hK.norm.mul hHm
  have ⟨hLeft, hRight⟩ := weightedTorusKernel_square_integrable hQm
    (fun z ↦ by rw [Real.norm_of_nonneg (hQ z)]; exact hD z) w
  let f (z : UnitTorus × UnitTorus) : ℂ := conj (w z.1) * K z * w z.2 * (2 * H z : ℝ)
  let g (z : UnitTorus × UnitTorus) : ℝ := Q z * ‖w z.1‖ ^ 2 + Q z * ‖w z.2‖ ^ 2
  have hDom (z : UnitTorus × UnitTorus) : ‖f z‖ ≤ g z := by
    simp only [f, g, norm_mul, Complex.norm_conj, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hH z))]
    have hEq : ‖w z.1‖ * ‖K z‖ * ‖w z.2‖ * (2 * H z) =
        Q z * (2 * ‖w z.1‖ * ‖w z.2‖) := by dsimp [Q, exponentialKernelMoment, H]; ring
    rw [hEq, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (hQ z)
    nlinarith only [sq_nonneg (‖w z.1‖ - ‖w z.2‖)]
  have hg : Integrable g (μ.prod μ) := hLeft.add hRight
  have hw : Measurable (w : UnitTorus → ℂ) := (Lp.stronglyMeasurable w).measurable
  have hf : Integrable f (μ.prod μ) := by
    refine hg.mono' ?_ (Eventually.of_forall hDom)
    exact ((((Complex.continuous_conj.measurable.comp (hw.comp measurable_fst)).mul hK).mul
      (hw.comp measurable_snd)).mul (Complex.continuous_ofReal.measurable.comp
        (measurable_const.mul hHm))).aestronglyMeasurable
  have hU : Integrable (fun x : UnitTorus ↦ ‖w x‖ ^ 2) μ := (Lp.memLp w).integrable_norm_pow (p := 2) (by decide)
  have h₁ : (∫ z, Q z * ‖w z.1‖ ^ 2 ∂(μ.prod μ)) ≤ E * ‖w‖ ^ 2 := by
    rw [integral_prod _ hLeft, ← complexL2_integral_norm_sq, ← integral_const_mul]
    refine integral_mono hLeft.integral_prod_left (hU.const_mul E) fun x ↦ ?_
    change (∫ y : UnitTorus, Q (x, y) * ‖w x‖ ^ 2 ∂μ) ≤ E * ‖w x‖ ^ 2
    rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right (hRow x) (sq_nonneg _)
  have h₂ : (∫ z, Q z * ‖w z.2‖ ^ 2 ∂(μ.prod μ)) ≤ E * ‖w‖ ^ 2 := by
    rw [integral_prod_symm _ hRight, ← complexL2_integral_norm_sq, ← integral_const_mul]
    refine integral_mono hRight.integral_prod_right (hU.const_mul E) fun y ↦ ?_
    change (∫ x : UnitTorus, Q (x, y) * ‖w y‖ ^ 2 ∂μ) ≤ E * ‖w y‖ ^ 2
    rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right (hCol y) (sq_nonneg _)
  rw [inner_kernelDoubleCommutator_exp ψ hK hB₀ hB u]
  change -(∫ z, f z ∂(μ.prod μ)).re / 2 ≤ E * ‖w‖ ^ 2
  have hFinal := ((norm_integral_le_integral_norm _).trans (integral_mono hf.norm hg hDom))
  rw [show (∫ z, g z ∂(μ.prod μ)) = _ from integral_add hLeft hRight] at hFinal
  have hRe := (neg_le_abs (∫ z, f z ∂(μ.prod μ)).re).trans (Complex.abs_re_le_norm _)
  linarith only [hRe, hFinal, h₁, h₂]

theorem screened_weight_gap_of_double_commutator {m τ c d : ℝ} (hm : 0 < m) (hτ : 0 < τ)
    (hc : 0 < c) (hd : d < c) (U : UnitTorusOperator)
    (hSym : ∀ x y, ⟪U x, y⟫_ℂ = ⟪x, U y⟫_ℂ)
    (hGap : ∀ v : UnitTorusDomain, c * ‖(v : UnitTorusL2)‖ ^ 2 ≤
      (⟪(v : UnitTorusL2), screenedOperator m τ hm hτ U v⟫_ℂ).re)
    (χ : C(UnitTorus, ℂ)) (hχ : ContDiff ℝ ∞ (fun x ↦ χ (torusProjection4 1 x)))
    (hReal : ∀ x, conj (χ x) = χ x) (f : UnitTorusL2)
    (hDefect : ∀ v : UnitTorusDomain,
      let M := torusMultiplication χ
      let e := unitDomainCutoff χ hχ
      let A := screenedOperator m τ hm hτ U;
      -(⟪(v : UnitTorusL2), A (e (e v)) - (M (A (e v)) + M (A (e v))) + M (M (A v))⟫_ℂ).re / 2 ≤
        d * ‖M (v : UnitTorusL2)‖ ^ 2) :
    ‖torusMultiplication χ (screenedInverse m τ hm hτ U f)‖ ≤
      (c - d)⁻¹ * ‖torusMultiplication χ f‖ := by
  let A := screenedOperator m τ hm hτ U
  let R := screenedInverse m τ hm hτ U
  let M := torusMultiplication χ
  let e := unitDomainCutoff χ hχ
  have hInv := (screenedInverse_of_positive_gap hm hτ hc U hSym hGap).1
  let v : UnitTorusDomain := ⟨R f, hInv.inDomain f⟩
  have hv : A v = f := hInv.apply_inverse f
  have he (v₀ : UnitTorusDomain) : (e v₀ : UnitTorusL2) = M (v₀ : UnitTorusL2) := unitDomainCutoff_coe χ hχ v₀
  have hID := re_shiftedForm_double_commutator A (screenedOperator_inner_symmetric hm hτ U hSym)
    M (fun x y ↦ (torusMultiplication_symmetric χ hReal x y).symm) e he v
  have hErr := hDefect v
  change -(⟪(v : UnitTorusL2), A (e (e v)) - (M (A (e v)) + M (A (e v))) + M (M (A v))⟫_ℂ).re / 2 ≤
    d * ‖M (v : UnitTorusL2)‖ ^ 2 at hErr
  have hF : (⟪(e (e v) : UnitTorusL2), A v⟫_ℂ).re ≤ ‖M (v : UnitTorusL2)‖ * ‖M f‖ := by
    rw [hv, he, ← torusMultiplication_symmetric χ hReal, he]
    exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  have h := hGap (e v)
  change c * ‖(e v : UnitTorusL2)‖ ^ 2 ≤ (⟪(e v : UnitTorusL2), A (e v)⟫_ℂ).re at h
  rw [hID, he] at h
  have hNorm : 0 ≤ ‖M (v : UnitTorusL2)‖ := norm_nonneg _
  rcases hNorm.eq_or_lt with hZero | hPositive
  · change ‖M (v : UnitTorusL2)‖ ≤ _
    rw [← hZero]
    exact mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hd.le)) (norm_nonneg _)
  · have hProduct : ((c - d) * ‖M (v : UnitTorusL2)‖) * ‖M (v : UnitTorusL2)‖ ≤
        ‖M f‖ * ‖M (v : UnitTorusL2)‖ := by
      nlinarith only [h, hErr, hF]
    rw [← div_eq_inv_mul, le_div_iff₀ (sub_pos.mpr hd), mul_comm]
    exact le_of_mul_le_mul_right hProduct hPositive

set_option maxHeartbeats 850000 in
theorem physicalScreenedInverse_exponential_weight {Ω : Type*} [MeasurableSpace Ω]
    {m τ c k D E : ℝ} (hm : 0 < m) (hτ : 0 < τ) (hc : 0 < c) (hk : 0 ≤ k)
    (hSmall : 4 * k ^ 2 + E < c) (U : ScreeningPotentialSection Ω) (sample : Ω)
    (hGap : ∀ v : UnitTorusDomain, c * ‖(v : UnitTorusL2)‖ ^ 2 ≤
      (⟪(v : UnitTorusL2), screenedOperator m τ hm hτ (U.operator sample) v⟫_ℂ).re)
    (ψ : C(UnitTorus, ℝ))
    (hχ : ContDiff ℝ ∞ (fun x ↦ unitTorusExponentialWeight ψ (torusProjection4 1 x)))
    (hGradient : ∀ j x, ‖unitCutoffJet (unitTorusExponentialWeight ψ) j 1 x‖ ≤ k * Real.exp (ψ x))
    (hUniform : ∀ z, exponentialKernelMoment (freeCorrectionKernel m τ) ψ z ≤ D)
    (hRow : ∀ x, (∫ y : UnitTorus, exponentialKernelMoment (freeCorrectionKernel m τ) ψ (x, y)) ≤ E)
    (hCol : ∀ y, (∫ x : UnitTorus, exponentialKernelMoment (freeCorrectionKernel m τ) ψ (x, y)) ≤ E)
    (f : UnitTorusL2) :
    let M := torusMultiplication (unitTorusExponentialWeight ψ)
    ‖M (screenedInverse m τ hm hτ (U.operator sample) f)‖ ≤ (c - (4 * k ^ 2 + E))⁻¹ * ‖M f‖ := by
  intro M
  let χ := unitTorusExponentialWeight ψ
  let e := unitDomainCutoff χ hχ
  let A := screenedOperator m τ hm hτ (U.operator sample)
  let L := freeCorrection m τ hm hτ
  let T := bareDomainOperator m
  let b := U.operator sample
  have hReal (x : UnitTorus) : conj (χ x) = χ x := Complex.conj_ofReal _
  have he (v : UnitTorusDomain) : (e v : UnitTorusL2) = M (v : UnitTorusL2) := unitDomainCutoff_coe χ hχ v
  have hA (v : UnitTorusDomain) : A v = T v + L (v : UnitTorusL2) - b (v : UnitTorusL2) := rfl
  have hComm (u : UnitTorusL2) : b (M u) = M (b u) := by
    apply Lp.ext
    filter_upwards [U.operator_coe sample (M u), U.operator_coe sample u, torusMultiplication_coe χ (b u),
      torusMultiplication_coe χ u] with x h₁ h₂ h₃ h₄
    rw [h₁, h₃, h₄, h₂]
    ring
  apply screened_weight_gap_of_double_commutator hm hτ hc hSmall b (U.operator_inner_symmetric sample) hGap χ hχ hReal f
  intro v
  let d : C(UnitTorus, ℝ) := ⟨fun x ↦ Real.exp (ψ x) ^ 2,
    (Real.continuous_exp.comp ψ.continuous).pow 2⟩
  have hd (x : UnitTorus) : Real.sqrt (d x) = Real.exp (ψ x) := Real.sqrt_sq (Real.exp_pos _).le
  have hD (u : UnitTorusL2) : dampingSquareRoot d u = M u := by
    apply Lp.ext
    filter_upwards [dampingSquareRoot_coe d u, torusMultiplication_coe χ u] with x h₁ h₂
    change dampingSquareRoot d u x = torusMultiplication χ u x
    rw [h₁, h₂, hd]
    rfl
  have hLocal := bareDomainOperator_cutoff_double_commutator_error_le m χ hχ hReal d hk
    (fun j x ↦ by rw [hd]; exact hGradient j x) v
  rw [hD] at hLocal
  let C₀ := T (e (e v)) - (M (T (e v)) + M (T (e v))) + M (M (T v))
  have hSplit : A (e (e v)) - (M (A (e v)) + M (A (e v))) + M (M (A v)) =
      C₀ + kernelDoubleCommutator L M (v : UnitTorusL2) := by
    simp only [hA, he, hComm, map_add, map_sub, C₀, kernelDoubleCommutator]
    abel
  have hNonlocal := re_kernelDoubleCommutator_le_exponentialMoment ψ
    (measurable_freeCorrectionKernel hm hτ)
    (tsum_nonneg fun k ↦ (correctionSymbol_pos hτ (massiveFrequency_pos hm k)).le)
    (freeCorrectionKernel_norm_le hm hτ) hUniform hRow hCol (v : UnitTorusL2)
  rw [← freeCorrection_eq_integralKernel hm hτ] at hNonlocal
  change -(⟪(v : UnitTorusL2), A (e (e v)) - (M (A (e v)) + M (A (e v))) + M (M (A v))⟫_ℂ).re / 2 ≤ _
  rw [hSplit, inner_add_right, Complex.add_re, add_mul]
  linarith only [hLocal, hNonlocal]

theorem norm_restricted_le_of_exponentialWeight (ψ : C(UnitTorus, ℝ))
    {E : Set UnitTorus} (hE : MeasurableSet E) {a : ℝ} (hψ : ∀ x ∈ E, a ≤ ψ x)
    (u : UnitTorusL2) :
    ‖restrictedTorusL2 E hE u‖ ≤ Real.exp (-a) * ‖torusMultiplication (unitTorusExponentialWeight ψ) u‖ := by
  have hRestrict : ⇑(restrictedTorusL2 E hE u) =ᵐ[(volume : Measure UnitTorus)] E.indicator u := MemLp.coeFn_toLp _
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hRestrict, torusMultiplication_coe (unitTorusExponentialWeight ψ) u] with x hx hχ
  rw [hx, hχ, norm_mul]
  change ‖E.indicator u x‖ ≤ Real.exp (-a) * (‖(Real.exp (ψ x) : ℂ)‖ * ‖u x‖)
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ← mul_assoc, ← Real.exp_add]
  by_cases h : x ∈ E
  · rw [indicator_of_mem h]
    exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp_iff.mpr (by linarith only [hψ x h]))
  · rw [indicator_of_not_mem h, norm_zero]
    positivity

theorem norm_exponentialWeight_source_le (ψ : C(UnitTorus, ℝ)) {E : Set UnitTorus}
    {b : ℝ} (hψ : ∀ x ∈ E, ψ x ≤ b) (f : UnitTorusL2)
    (hf : ∀ᵐ x ∂(volume : Measure UnitTorus), x ∉ E → f x = 0) :
    ‖torusMultiplication (unitTorusExponentialWeight ψ) f‖ ≤ Real.exp b * ‖f‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hf, torusMultiplication_coe (unitTorusExponentialWeight ψ) f] with x hx hχ
  rw [hχ, norm_mul]
  change ‖(Real.exp (ψ x) : ℂ)‖ * ‖f x‖ ≤ Real.exp b * ‖f x‖
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  by_cases h : x ∈ E
  · exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hψ x h)) (norm_nonneg _)
  · simp [hx h]

theorem norm_restricted_screenedInverse_le_of_weight (ψ : C(UnitTorus, ℝ))
    (R : UnitTorusOperator) {E F : Set UnitTorus} (hF : MeasurableSet F)
    {a b C : ℝ} (hC : 0 ≤ C) (hE : ∀ x ∈ E, ψ x ≤ b) (hSep : ∀ x ∈ F, a ≤ ψ x)
    (f : UnitTorusL2) (hf : ∀ᵐ x ∂(volume : Measure UnitTorus), x ∉ E → f x = 0)
    (hWeight : let M := torusMultiplication (unitTorusExponentialWeight ψ); ‖M (R f)‖ ≤ C * ‖M f‖) :
    ‖restrictedTorusL2 F hF (R f)‖ ≤ C * Real.exp (b - a) * ‖f‖ := by
  refine (norm_restricted_le_of_exponentialWeight ψ hF hSep (R f)).trans ?_
  refine (mul_le_mul_of_nonneg_left (hWeight.trans (mul_le_mul_of_nonneg_left
    (norm_exponentialWeight_source_le ψ hE f hf) hC)) (Real.exp_pos _).le).trans_eq ?_
  rw [Real.exp_sub, div_eq_mul_inv, Real.exp_neg]
  ring

end FixedMass
