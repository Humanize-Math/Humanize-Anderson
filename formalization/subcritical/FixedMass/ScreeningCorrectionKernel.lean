import FixedMass.FourierConnector
import FixedMass.ScreeningPhysicalKernelIMS

/-! The free smoothing correction is a bounded physical convolution
kernel, constructed from its absolutely convergent Fourier series. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ComplexConjugate ContinuousMap ENNReal InnerProductSpace FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 600000

theorem correctionSymbol_le_halfHeat {τ x : ℝ} (hτ : 0 < τ) (hx : 0 < x) :
    correctionSymbol τ x ≤ (2 / τ) * freeHeatSymbol (τ / 2) x := by
  let a := (τ / 2) * x
  have ha : 0 < a := mul_pos (half_pos hτ) hx
  have hE : 1 < Real.exp a := by simpa only [Real.exp_zero] using Real.exp_strictMono ha
  have hEx : Real.exp (τ * x) = Real.exp a * Real.exp a := by
    rw [show τ * x = a + a by dsimp only [a]; ring, Real.exp_add]
  have hDen : 0 < Real.exp a * (Real.exp a - 1) := mul_pos (Real.exp_pos _) (sub_pos.mpr hE)
  have hBound : Real.exp a * (Real.exp a - 1) ≤ Real.exp (τ * x) - 1 := by
    rw [hEx]
    linarith only [hE]
  have hFrac : correctionSymbol τ x ≤ correctionSymbol (τ / 2) x * freeHeatSymbol (τ / 2) x := by
    unfold correctionSymbol freeHeatSymbol
    rw [show -(τ / 2) * x = -a by dsimp only [a]; ring]
    have hEq : x / (Real.exp a - 1) * Real.exp (-a) = x / (Real.exp a * (Real.exp a - 1)) := by
      rw [Real.exp_neg]
      field_simp [Real.exp_ne_zero, sub_ne_zero.mpr hE.ne']
      exact Or.inl (mul_comm _ _)
    rw [hEq]
    exact div_le_div_of_nonneg_left hx.le hDen hBound
  refine hFrac.trans (mul_le_mul_of_nonneg_right ?_ (freeHeatSymbol_pos _ _).le)
  simpa only [inv_div] using correctionSymbol_le_inv_time (half_pos hτ) hx

theorem summable_correctionSymbol {m τ : ℝ} (hm : 0 < m) (hτ : 0 < τ) :
    Summable (fun k : Grid 4 => correctionSymbol τ (massiveFrequency m k)) := by
  have hHeat := (heatConnectorWeight_summable (m := m) (half_pos hτ)).mul_left (2 / τ ^ 2)
  have hEq (k : Grid 4) : (2 / τ ^ 2) * heatConnectorWeight m (τ / 2) k =
      (2 / τ) * freeHeatSymbol (τ / 2) (massiveFrequency m k) := by
    unfold heatConnectorWeight
    field_simp [hτ.ne']
    ring
  simp_rw [hEq] at hHeat
  exact Summable.of_nonneg_of_le (fun k => (correctionSymbol_pos hτ (massiveFrequency_pos hm k)).le)
    (fun k => correctionSymbol_le_halfHeat hτ (massiveFrequency_pos hm k)) hHeat

private theorem unitMode_norm_one (k : Grid 4) (x : UnitTorus) : ‖torusOperatorModeFn 1 k x‖ = 1 := by
  simp [torusOperatorModeFn, norm_prod, Circle.norm_coe]

/-- Translation-invariant correction kernel, written as the sum of
its physical rank-one Fourier kernels. -/
def freeCorrectionKernel (m τ : ℝ) (z : UnitTorus × UnitTorus) : ℂ :=
  ∑' k : Grid 4, (correctionSymbol τ (massiveFrequency m k) : ℂ) *
    torusOperatorModeFn 1 k z.1 * conj (torusOperatorModeFn 1 k z.2)

theorem continuous_freeCorrectionKernel {m τ : ℝ} (hm : 0 < m) (hτ : 0 < τ) :
    Continuous (freeCorrectionKernel m τ) := by
  let F (k : Grid 4) : C(UnitTorus × UnitTorus, ℂ) := ⟨fun z =>
    (correctionSymbol τ (massiveFrequency m k) : ℂ) *
      torusOperatorModeFn 1 k z.1 * conj (torusOperatorModeFn 1 k z.2),
      (continuous_const.mul ((torusSmoothMode_continuous k).comp continuous_fst)).mul
        (Complex.continuous_conj.comp ((torusSmoothMode_continuous k).comp continuous_snd))⟩
  have hB (k : Grid 4) : ‖F k‖ ≤ correctionSymbol τ (massiveFrequency m k) := by
    have hPos := (correctionSymbol_pos hτ (massiveFrequency_pos hm k)).le
    apply (ContinuousMap.norm_le _ hPos).2
    intro z
    simp only [F, ContinuousMap.coe_mk, norm_mul, Complex.norm_conj, unitMode_norm_one, mul_one,
      Complex.norm_real, Real.norm_of_nonneg hPos, le_refl]
  have hS : Summable F := (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hB
    (summable_correctionSymbol hm hτ)).of_norm
  have hEq : freeCorrectionKernel m τ = ⇑(∑' k, F k) := by
    funext z
    exact ((ContinuousMap.evalCLM ℂ z).map_tsum hS).symm
  rw [hEq]
  exact ContinuousMap.continuous _

theorem measurable_freeCorrectionKernel {m τ : ℝ} (hm : 0 < m) (hτ : 0 < τ) :
    Measurable (freeCorrectionKernel m τ) := (continuous_freeCorrectionKernel hm hτ).measurable

theorem freeCorrectionKernel_norm_le {m τ : ℝ} (hm : 0 < m) (hτ : 0 < τ)
    (z : UnitTorus × UnitTorus) :
    ‖freeCorrectionKernel m τ z‖ ≤ ∑' k : Grid 4, correctionSymbol τ (massiveFrequency m k) := by
  unfold freeCorrectionKernel
  have hNR (k : Grid 4) : ‖(correctionSymbol τ (massiveFrequency m k) : ℂ) *
      torusOperatorModeFn 1 k z.1 * conj (torusOperatorModeFn 1 k z.2)‖ = correctionSymbol τ (massiveFrequency m k) := by
    simp only [norm_mul, Complex.norm_conj, unitMode_norm_one, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (correctionSymbol_pos hτ (massiveFrequency_pos hm k)).le]
  have hSummable := summable_correctionSymbol hm hτ
  apply (norm_tsum_le_tsum_norm (by simpa only [hNR] using hSummable)).trans_eq
  exact tsum_congr hNR

private theorem freeCorrectionKernel_integral_apply {m τ : ℝ} (hm : 0 < m) (hτ : 0 < τ)
    (f : UnitTorusL2) (x : UnitTorus) :
    (∫ y : UnitTorus, freeCorrectionKernel m τ (x,y) * f y) =
      ∑' k : Grid 4, (correctionSymbol τ (massiveFrequency m k) : ℂ) * torusOperatorModeFn 1 k x *
        (torusOperatorFourierBasis 1).repr f k := by
  let F (k : Grid 4) (y : UnitTorus) := (correctionSymbol τ (massiveFrequency m k) : ℂ) *
    torusOperatorModeFn 1 k x * conj (torusOperatorModeFn 1 k y) * f y
  have hf : Integrable f := (Lp.memLp f).integrable (by norm_num)
  have hNorm (k : Grid 4) (y : UnitTorus) : ‖F k y‖ = correctionSymbol τ (massiveFrequency m k) * ‖f y‖ := by
    simp only [F, norm_mul, Complex.norm_conj, unitMode_norm_one, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (correctionSymbol_pos hτ (massiveFrequency_pos hm k)).le]
  have hF (k : Grid 4) : Integrable (F k) := by
    have hM : Measurable (F k) := by
      apply Measurable.mul _ (Lp.stronglyMeasurable f).measurable
      exact measurable_const.mul (Complex.continuous_conj.measurable.comp (torusSmoothMode_continuous k).measurable)
    exact (hf.norm.const_mul _).mono' hM.aestronglyMeasurable (.of_forall fun y => le_of_eq (hNorm k y))
  have hSum : Summable (fun k : Grid 4 => ∫ y : UnitTorus, ‖F k y‖) := by
    simp_rw [hNorm, integral_const_mul]
    exact (summable_correctionSymbol hm hτ).mul_right _
  have hComm (y : UnitTorus) : freeCorrectionKernel m τ (x,y) * f y = ∑' k : Grid 4, F k y := by
    rw [freeCorrectionKernel, ← tsum_mul_right]
  simp_rw [hComm, ← integral_tsum_of_summable_integral_norm hF hSum]
  apply tsum_congr
  intro k
  have hReassoc (y : UnitTorus) : F k y = (correctionSymbol τ (massiveFrequency m k) : ℂ) *
      torusOperatorModeFn 1 k x * (conj (torusOperatorModeFn 1 k y) * f y) := by
    simp only [F, mul_assoc]
  simp_rw [hReassoc, integral_const_mul, torusSmoothBasis_repr]

private theorem unitKernelBasis_repr_apply (j k : Grid 4) :
    (torusOperatorFourierBasis 1).repr ((torusOperatorFourierBasis 1) j) k =
      if k = j then 1 else 0 := by
  rw [HilbertBasis.repr_self, lp.coeFn_single, Pi.single_apply]

theorem freeCorrection_eq_integralKernel {m τ : ℝ} (hm : 0 < m) (hτ : 0 < τ) :
    freeCorrection m τ hm hτ = boundedIntegralKernelOperator (measurable_freeCorrectionKernel hm hτ)
      (tsum_nonneg fun k => (correctionSymbol_pos hτ (massiveFrequency_pos hm k)).le)
      (freeCorrectionKernel_norm_le hm hτ) := by
  let e := torusOperatorFourierBasis 1
  let V := freeCorrection m τ hm hτ
  let T : UnitTorusOperator := boundedIntegralKernelOperator (measurable_freeCorrectionKernel hm hτ)
      (tsum_nonneg fun k => (correctionSymbol_pos hτ (massiveFrequency_pos hm k)).le)
      (freeCorrectionKernel_norm_le hm hτ)
  have hT (j : Grid 4) : T (e j) = (correctionSymbol τ (massiveFrequency m j) : ℂ) • e j := by
    apply Lp.ext
    have hT' : ⇑(T (e j)) =ᵐ[(volume : Measure UnitTorus)]
        boundedIntegralKernelFn volume (freeCorrectionKernel m τ) (e j) :=
      boundedIntegralKernelOperator_coe _ _ _ _
    have he : ⇑(e j) =ᵐ[(volume : Measure UnitTorus)] torusOperatorModeFn 1 j := by
      rw [show e j = torusOperatorMode 1 j from torusOperatorFourierBasis_apply j]
      exact torusOperatorMode_coe j
    filter_upwards [hT', Lp.coeFn_smul (correctionSymbol τ (massiveFrequency m j) : ℂ) (e j), he] with x hx h2 h3
    rw [hx, h2, Pi.smul_apply, smul_eq_mul, h3]
    unfold boundedIntegralKernelFn
    rw [freeCorrectionKernel_integral_apply hm hτ, tsum_eq_single j]
    · rw [show (torusOperatorFourierBasis 1).repr (e j) j = 1 from by rw [show e j = (torusOperatorFourierBasis 1) j from rfl,
        unitKernelBasis_repr_apply, if_pos rfl], mul_one]
    · intro k hkj
      rw [show e j = (torusOperatorFourierBasis 1) j from rfl, unitKernelBasis_repr_apply, if_neg hkj, mul_zero]
  have hV (j : Grid 4) : V (e j) = (correctionSymbol τ (massiveFrequency m j) : ℂ) • e j := by
    apply e.repr.injective
    ext k
    change e.repr (freeCorrection m τ hm hτ (e j)) k = _
    rw [freeCorrection_repr, map_smul]
    change (correctionSymbol τ (massiveFrequency m k) : ℂ) * e.repr (e j) k =
      (correctionSymbol τ (massiveFrequency m j) : ℂ) * e.repr (e j) k
    by_cases hkj : k = j
    · rw [hkj]
    · rw [show e.repr (e j) k = 0 from (unitKernelBasis_repr_apply j k).trans (if_neg hkj), mul_zero, mul_zero]
  change V = T
  ext f : 1
  apply ((e.hasSum_repr f).mapL V).unique
  convert (e.hasSum_repr f).mapL T using 1
  funext k
  simp only [map_smul, hV, hT]

private theorem unitCharacter_eq_conj_mode (k : Grid 4) (x : UnitTorus) :
    compactTorusCharacter 1 k x = conj (torusOperatorModeFn 1 k x) := by
  obtain ⟨z,rfl⟩ : ∃ z : Coordinates 4, torusProjection4 1 z = x :=
    ⟨torusRepresentative4 1 x,torusProjection4_representative 1 x⟩
  simp only [compactTorusCharacter_projection, spatialCharacter, Finset.mul_sum, Complex.exp_sum,
    torusOperatorModeFn, torusProjection4, inv_one, one_pow, Complex.ofReal_one, one_mul, map_prod]
  apply Finset.prod_congr rfl
  intro j _
  rw [fourier_coe_apply, ← Complex.exp_conj]
  congr 1
  simp only [periodicFrequency, gridPoint, div_one, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_intCast, Complex.ofReal_one, inv_one, map_mul, Complex.conj_ofReal, Complex.conj_I,
    map_ofNat, map_intCast]
  ring

theorem freeCorrectionKernel_sub (m τ : ℝ) (x y : UnitTorus) :
    freeCorrectionKernel m τ (x,y) = freeCorrectionKernel m τ (x - y,0) := by
  unfold freeCorrectionKernel
  apply tsum_congr
  intro k
  have hZero : torusOperatorModeFn 1 k (0 : UnitTorus) = 1 := by
    simp [torusOperatorModeFn]
  rw [hZero, map_one, mul_one, torusOperatorModeFn_sub, unitCharacter_eq_conj_mode, mul_assoc]

/-- Translation invariance reduces both weighted kernel moments to a
single integral at the origin. -/
theorem freeCorrectionKernel_second_moments (m τ : ℝ) (x : UnitTorus) :
    (∫ y : UnitTorus, ‖freeCorrectionKernel m τ (x,y)‖ * dist x y ^ 2) =
      (∫ z : UnitTorus, ‖freeCorrectionKernel m τ (z,0)‖ * dist z 0 ^ 2) ∧
    (∫ y : UnitTorus, ‖freeCorrectionKernel m τ (y,x)‖ * dist y x ^ 2) =
      (∫ z : UnitTorus, ‖freeCorrectionKernel m τ (z,0)‖ * dist z 0 ^ 2) := by
  let F (z : UnitTorus) : ℝ := ‖freeCorrectionKernel m τ (z,0)‖ * dist z 0 ^ 2
  let μ : Measure UnitTorus := volume
  have hDist (y z : UnitTorus) : dist (y - z) 0 = dist y z := by
    simpa only [sub_self] using dist_sub_right y z z
  constructor
  · have hEq (y : UnitTorus) : ‖freeCorrectionKernel m τ (x,y)‖ * dist x y ^ 2 = F (x - y) := by
      simp only [F, hDist, freeCorrectionKernel_sub m τ x y]
    simp_rw [hEq]
    let e := (MeasurableEquiv.neg UnitTorus).trans (MeasurableEquiv.addLeft x)
    have hNeg : MeasurePreserving (MeasurableEquiv.neg UnitTorus) μ μ := by
      change MeasurePreserving (MeasurableEquiv.neg UnitTorus) volume volume
      rw [volume_pi]
      exact measurePreserving_pi (fun _ : Fin 4 => (volume : Measure (AddCircle (1 : ℝ))))
        (fun _ : Fin 4 => (volume : Measure (AddCircle (1 : ℝ))))
        (fun _ => Measure.measurePreserving_neg (volume : Measure (AddCircle (1 : ℝ))))
    have hE : MeasurePreserving e μ μ := (measurePreserving_add_left μ x).comp hNeg
    have hInt := MeasurePreserving.integral_comp' (f := e) hE F
    change (∫ y : UnitTorus, F (x + -y) ∂μ) = ∫ y : UnitTorus, F y ∂μ at hInt
    simpa only [← sub_eq_add_neg] using hInt
  · have hEq (y : UnitTorus) : ‖freeCorrectionKernel m τ (y,x)‖ * dist y x ^ 2 = F ((-x) + y) := by
      rw [← sub_eq_neg_add]
      simp only [F, hDist, freeCorrectionKernel_sub m τ y x]
    simp_rw [hEq]
    exact MeasurePreserving.integral_comp' (f := MeasurableEquiv.addLeft (-x)) (measurePreserving_add_left μ (-x)) F

def freeCorrectionKernel_secondMoment (m τ : ℝ) : ℝ :=
  ∫ z : UnitTorus, ‖freeCorrectionKernel m τ (z,0)‖ * dist z 0 ^ 2

theorem norm_screeningCorrectionDefect_inner_le_secondMoment {J : Type*}
    (s : Finset J) (χ : J → C(UnitTorus, ℂ))
    (hReal : ∀ j x, conj (χ j x) = χ j x) (hPart : ∀ x : UnitTorus, ∑ j ∈ s, χ j x ^ 2 = 1)
    {m τ C : ℝ} (hm : 0 < m) (hτ : 0 < τ) (hC : 0 ≤ C)
    (hDiff : ∀ x y : UnitTorus, (∑ j ∈ s, ‖χ j x - χ j y‖ ^ 2) ≤ C * dist x y ^ 2)
    (u : UnitTorusL2) :
    ‖⟪u,screeningCorrectionDefect s χ (freeCorrection m τ hm hτ) u⟫_ℂ‖ ≤
      (C * freeCorrectionKernel_secondMoment m τ / 2) * ‖u‖ ^ 2 := by
  let B := ∑' k : Grid 4, correctionSymbol τ (massiveFrequency m k)
  have hB : 0 ≤ B := tsum_nonneg fun k => (correctionSymbol_pos hτ (massiveFrequency_pos hm k)).le
  have hDist (x y : UnitTorus) : dist x y ≤ 1 / 2 := by
    apply (dist_pi_le_iff (by norm_num)).2
    intro j
    rw [dist_eq_norm]
    simpa only [abs_one] using AddCircle.norm_le_half_period (1 : ℝ) (x := x j - y j) one_ne_zero
  have hBd (z : UnitTorus × UnitTorus) : ‖freeCorrectionKernel m τ z‖ * dist z.1 z.2 ^ 2 ≤ B * (1 / 2) ^ 2 :=
    mul_le_mul (freeCorrectionKernel_norm_le hm hτ z) (pow_le_pow_left₀ dist_nonneg (hDist z.1 z.2) 2)
      (sq_nonneg _) hB
  rw [freeCorrection_eq_integralKernel hm hτ]
  exact norm_screeningCorrectionDefect_inner_le_of_kernel_moment s χ hReal hPart
    (measurable_freeCorrectionKernel hm hτ) hB (freeCorrectionKernel_norm_le hm hτ) hC hBd
    (fun x => (freeCorrectionKernel_second_moments m τ x).1.le)
    (fun x => (freeCorrectionKernel_second_moments m τ x).2.le) hDiff u

end FixedMass
