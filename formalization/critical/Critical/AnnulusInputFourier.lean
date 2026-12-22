import Critical.AnnulusInputArc
import Critical.MeterPreimage
import Critical.DecayFourier
import FixedMass.ScreeningCorrectionKernel

/-! Uniformly summable tensor Fourier correction. The integral operator identification follows the rank-one argument in FixedMass.ScreeningCorrectionKernel. -/
noncomputable section
namespace Critical.Decay.WarmLine
open FixedMass PAM4D MeasureTheory Modes
open scoped FixedMass ComplexConjugate InnerProductSpace ENNReal ContinuousMap Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 650000

open Shield.Method.Vary.Gauge.Shot (boost)

theorem positive {G : KineticMatrix} (hG : matrixCube G (1/8)) {τ : ℝ} (hτ : 0 < τ)
    (k : Grid 4) : 0 < power G τ k :=
  mul_pos (Real.exp_pos _) (correctionSymbol_pos hτ (MatrixLine.positive hG k))

theorem summable {G : KineticMatrix} (hG : matrixCube G (1/8)) {τ : ℝ} (hτ : 0 < τ) :
    Summable (fun k : Grid 4 => power G τ k) := by
  have hHeat := (heatConnectorWeight_summable (m := 1)
    (show 0 < τ/8 by positivity)).mul_left (8 / τ ^ 2)
  have he (k : Grid 4) : (8 / τ ^ 2) * heatConnectorWeight 1 (τ/8) k =
      (2 / τ) * freeHeatSymbol (τ / 8) (massiveFrequency 1 k) := by
    unfold heatConnectorWeight
    field_simp [hτ.ne']
    ring
  simp_rw [he] at hHeat
  refine Summable.of_nonneg_of_le (fun k => (positive hG hτ k).le)
    (fun k => (mul_le_mul_of_nonneg_left (correctionSymbol_le_halfHeat hτ
      (MatrixLine.positive hG k)) (Real.exp_pos _).le).trans ?_) hHeat
  rw [mul_left_comm,freeHeatSymbol,freeHeatSymbol,← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have hl := (matrixHeat G hG).lower k
  change 1 + frequency k ≤ 2 * matrixSymbol G k at hl
  rw [show massiveFrequency 1 k = 1+frequency k from rfl]
  linarith only [mul_le_mul_of_nonneg_left hl hτ.le,
    mul_pos hτ (MatrixLine.positive hG k),hτ]

private theorem unitMode_norm_one (k : Grid 4) (x : UnitTorus) : ‖torusOperatorModeFn 1 k x‖ = 1 := by
  simp [torusOperatorModeFn, norm_prod, Circle.norm_coe]

/-- Translation-invariant correction kernel, written as the sum of
its physical rank-one Fourier kernels. -/
def convolution (G : KineticMatrix) (τ : ℝ) (z : UnitTorus × UnitTorus) : ℂ :=
  ∑' k : Grid 4, (power G τ k : ℂ) *
    torusOperatorModeFn 1 k z.1 * conj (torusOperatorModeFn 1 k z.2)

theorem continuous_convolution {G : KineticMatrix} {τ : ℝ} (hG : matrixCube G (1/8)) (hτ : 0 < τ) :
    Continuous (convolution G τ) := by
  let F (k : Grid 4) : C(UnitTorus × UnitTorus, ℂ) := ⟨fun z =>
    (power G τ k : ℂ) *
      torusOperatorModeFn 1 k z.1 * conj (torusOperatorModeFn 1 k z.2),
      (continuous_const.mul ((torusSmoothMode_continuous k).comp continuous_fst)).mul
        (Complex.continuous_conj.comp ((torusSmoothMode_continuous k).comp continuous_snd))⟩
  have hB (k : Grid 4) : ‖F k‖ ≤ power G τ k := by
    have hPos := (positive hG hτ k).le
    apply (ContinuousMap.norm_le _ hPos).2
    intro z
    simp only [F, ContinuousMap.coe_mk, norm_mul, Complex.norm_conj, unitMode_norm_one, mul_one,
      Complex.norm_real, Real.norm_of_nonneg hPos, le_refl]
  have hS : Summable F := (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hB
    (summable hG hτ)).of_norm
  have hEq : convolution G τ = ⇑(∑' k, F k) := by
    funext z
    exact ((ContinuousMap.evalCLM ℂ z).map_tsum hS).symm
  rw [hEq]
  exact ContinuousMap.continuous _

theorem measurable_convolution {G : KineticMatrix} {τ : ℝ} (hG : matrixCube G (1/8)) (hτ : 0 < τ) :
    Measurable (convolution G τ) := (continuous_convolution hG hτ).measurable

theorem convolution_norm_le {G : KineticMatrix} {τ : ℝ} (hG : matrixCube G (1/8)) (hτ : 0 < τ)
    (z : UnitTorus × UnitTorus) :
    ‖convolution G τ z‖ ≤ ∑' k : Grid 4, power G τ k := by
  unfold convolution
  have hNR (k : Grid 4) : ‖(power G τ k : ℂ) *
      torusOperatorModeFn 1 k z.1 * conj (torusOperatorModeFn 1 k z.2)‖ = power G τ k := by
    simp only [norm_mul, Complex.norm_conj, unitMode_norm_one, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (positive hG hτ k).le]
  have hSummable := summable hG hτ
  apply (norm_tsum_le_tsum_norm (by simpa only [hNR] using hSummable)).trans_eq
  exact tsum_congr hNR

private theorem convolution_integral_apply {G : KineticMatrix} {τ : ℝ} (hG : matrixCube G (1/8)) (hτ : 0 < τ)
    (f : UnitTorusL2) (x : UnitTorus) :
    (∫ y : UnitTorus, convolution G τ (x,y) * f y) =
      ∑' k : Grid 4, (power G τ k : ℂ) * torusOperatorModeFn 1 k x *
        (torusOperatorFourierBasis 1).repr f k := by
  let F (k : Grid 4) (y : UnitTorus) := (power G τ k : ℂ) *
    torusOperatorModeFn 1 k x * conj (torusOperatorModeFn 1 k y) * f y
  have hf : Integrable f := (Lp.memLp f).integrable (by norm_num)
  have hNorm (k : Grid 4) (y : UnitTorus) : ‖F k y‖ = power G τ k * ‖f y‖ := by
    simp only [F, norm_mul, Complex.norm_conj, unitMode_norm_one, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (positive hG hτ k).le]
  have hF (k : Grid 4) : Integrable (F k) := by
    have hM : Measurable (F k) := by
      apply Measurable.mul _ (Lp.stronglyMeasurable f).measurable
      exact measurable_const.mul (Complex.continuous_conj.measurable.comp (torusSmoothMode_continuous k).measurable)
    exact (hf.norm.const_mul _).mono' hM.aestronglyMeasurable (.of_forall fun y => le_of_eq (hNorm k y))
  have hSum : Summable (fun k : Grid 4 => ∫ y : UnitTorus, ‖F k y‖) := by
    simp_rw [hNorm, integral_const_mul]
    exact (summable hG hτ).mul_right _
  have hComm (y : UnitTorus) : convolution G τ (x,y) * f y = ∑' k : Grid 4, F k y := by
    rw [convolution, ← tsum_mul_right]
  simp_rw [hComm, ← integral_tsum_of_summable_integral_norm hF hSum]
  apply tsum_congr
  intro k
  have hReassoc (y : UnitTorus) : F k y = (power G τ k : ℂ) *
      torusOperatorModeFn 1 k x * (conj (torusOperatorModeFn 1 k y) * f y) := by
    simp only [F, mul_assoc]
  simp_rw [hReassoc, integral_const_mul, torusSmoothBasis_repr]

private theorem unitKernelBasis_repr_apply (j k : Grid 4) :
    (torusOperatorFourierBasis 1).repr ((torusOperatorFourierBasis 1) j) k =
      if k = j then 1 else 0 := by
  rw [HilbertBasis.repr_self, lp.coeFn_single, Pi.single_apply]

theorem operator_eq {G : KineticMatrix} {τ : ℝ} (hG : matrixCube G (1/8)) (hτ : 0 < τ) :
    boost (matrixHeat G hG) hτ = boundedIntegralKernelOperator (measurable_convolution hG hτ)
      (tsum_nonneg fun k => (positive hG hτ k).le)
      (convolution_norm_le hG hτ) := by
  let e := torusOperatorFourierBasis 1
  let V := boost (matrixHeat G hG) hτ
  let T : UnitTorusOperator := boundedIntegralKernelOperator (measurable_convolution hG hτ)
      (tsum_nonneg fun k => (positive hG hτ k).le)
      (convolution_norm_le hG hτ)
  have hT (j : Grid 4) : T (e j) = (power G τ j : ℂ) • e j := by
    apply Lp.ext
    have hT' : ⇑(T (e j)) =ᵐ[(volume : Measure UnitTorus)]
        boundedIntegralKernelFn volume (convolution G τ) (e j) :=
      boundedIntegralKernelOperator_coe _ _ _ _
    have he : ⇑(e j) =ᵐ[(volume : Measure UnitTorus)] torusOperatorModeFn 1 j := by
      rw [show e j = torusOperatorMode 1 j from torusOperatorFourierBasis_apply j]
      exact torusOperatorMode_coe j
    filter_upwards [hT', Lp.coeFn_smul (power G τ j : ℂ) (e j), he] with x hx h2 h3
    rw [hx, h2, Pi.smul_apply, smul_eq_mul, h3]
    unfold boundedIntegralKernelFn
    rw [convolution_integral_apply hG hτ, tsum_eq_single j]
    · rw [show (torusOperatorFourierBasis 1).repr (e j) j = 1 from by rw [show e j = (torusOperatorFourierBasis 1) j from rfl,
        unitKernelBasis_repr_apply, if_pos rfl], mul_one]
    · intro k hkj
      rw [show e j = (torusOperatorFourierBasis 1) j from rfl, unitKernelBasis_repr_apply, if_neg hkj, mul_zero]
  have hV (j : Grid 4) : V (e j) = (power G τ j : ℂ) • e j := by
    apply e.repr.injective
    ext k
    change e.repr (boost (matrixHeat G hG) hτ (e j)) k = _
    rw [boost,torusFourierMultiplier_repr, map_smul]
    change (power G τ k : ℂ) * e.repr (e j) k =
      (power G τ j : ℂ) * e.repr (e j) k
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

theorem convolution_sub (G : KineticMatrix) (τ : ℝ) (x y : UnitTorus) :
    convolution G τ (x,y) = convolution G τ (x - y,0) := by
  unfold convolution
  apply tsum_congr
  intro k
  have hZero : torusOperatorModeFn 1 k (0 : UnitTorus) = 1 := by
    simp [torusOperatorModeFn]
  rw [hZero, map_one, mul_one, torusOperatorModeFn_sub, unitCharacter_eq_conj_mode, mul_assoc]

end Critical.Decay.WarmLine


