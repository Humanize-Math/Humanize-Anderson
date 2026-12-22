import Critical.MaskSymbolDecay
import FixedMass.ScreeningCorrectionKernel

/-!
# Integral kernels of summable torus multipliers

This extends the Fourier kernel argument of FixedMass.ScreeningCorrectionKernel
to arbitrary absolutely summable complex multipliers. Both weighted spatial
integrals reduce to a single integral at the origin.
-/

open Filter Function MeasureTheory PAM4D Set FixedMass
open scoped BigOperators ComplexConjugate ContinuousMap ENNReal InnerProductSpace FixedMass

noncomputable section
namespace Critical.Shield.Symbol
local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 600000

def kernel (a : Grid 4 → ℂ) (z : UnitTorus × UnitTorus) : ℂ :=
  ∑' k : Grid 4, a k *
    torusOperatorModeFn 1 k z.1 * conj (torusOperatorModeFn 1 k z.2)

theorem continuous_kernel {a : Grid 4 → ℂ} (ha : Summable (fun k => ‖a k‖)) :
    Continuous (kernel a) := by
  let F (k : Grid 4) : C(UnitTorus × UnitTorus, ℂ) := ⟨fun z =>
    a k *
      torusOperatorModeFn 1 k z.1 * conj (torusOperatorModeFn 1 k z.2),
      (continuous_const.mul ((torusSmoothMode_continuous k).comp continuous_fst)).mul
        (Complex.continuous_conj.comp ((torusSmoothMode_continuous k).comp continuous_snd))⟩
  have hB (k : Grid 4) : ‖F k‖ ≤ ‖a k‖ := by
    have hPos := norm_nonneg (a k)
    apply (ContinuousMap.norm_le _ hPos).2
    intro z
    simp only [F, ContinuousMap.coe_mk, norm_mul, Complex.norm_conj, unitKernelMode_norm, mul_one, le_refl]
  have hS : Summable F := (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hB
    ha).of_norm
  have hEq : kernel a = ⇑(∑' k, F k) := by
    funext z
    exact ((ContinuousMap.evalCLM ℂ z).map_tsum hS).symm
  rw [hEq]
  exact ContinuousMap.continuous _

theorem measurable_kernel {a : Grid 4 → ℂ} (ha : Summable (fun k => ‖a k‖)) :
    Measurable (kernel a) := (continuous_kernel ha).measurable

theorem kernel_norm_le {a : Grid 4 → ℂ} (ha : Summable (fun k => ‖a k‖))
    (z : UnitTorus × UnitTorus) :
    ‖kernel a z‖ ≤ ∑' k : Grid 4, ‖a k‖ := by
  unfold kernel
  have hNR (k : Grid 4) : ‖a k *
      torusOperatorModeFn 1 k z.1 * conj (torusOperatorModeFn 1 k z.2)‖ = ‖a k‖ := by
    simp only [norm_mul, Complex.norm_conj, unitKernelMode_norm, mul_one]
  have hSummable := ha
  apply (norm_tsum_le_tsum_norm (by simpa only [hNR] using hSummable)).trans_eq
  exact tsum_congr hNR

private theorem kernel_integral_apply {a : Grid 4 → ℂ} (ha : Summable (fun k => ‖a k‖))
    (f : UnitTorusL2) (x : UnitTorus) :
    (∫ y : UnitTorus, kernel a (x,y) * f y) =
      ∑' k : Grid 4, a k * torusOperatorModeFn 1 k x *
        (torusOperatorFourierBasis 1).repr f k := by
  let F (k : Grid 4) (y : UnitTorus) := a k *
    torusOperatorModeFn 1 k x * conj (torusOperatorModeFn 1 k y) * f y
  have hf : Integrable f := (Lp.memLp f).integrable (by norm_num)
  have hNorm (k : Grid 4) (y : UnitTorus) : ‖F k y‖ = ‖a k‖ * ‖f y‖ := by
    simp only [F, norm_mul, Complex.norm_conj, unitKernelMode_norm, mul_one]
  have hF (k : Grid 4) : Integrable (F k) := by
    have hM : Measurable (F k) := by
      apply Measurable.mul _ (Lp.stronglyMeasurable f).measurable
      exact measurable_const.mul (Complex.continuous_conj.measurable.comp (torusSmoothMode_continuous k).measurable)
    exact (hf.norm.const_mul _).mono' hM.aestronglyMeasurable (.of_forall fun y => le_of_eq (hNorm k y))
  have hSum : Summable (fun k : Grid 4 => ∫ y : UnitTorus, ‖F k y‖) := by
    simp_rw [hNorm, integral_const_mul]
    exact ha.mul_right _
  have hComm (y : UnitTorus) : kernel a (x,y) * f y = ∑' k : Grid 4, F k y := by
    rw [kernel, ← tsum_mul_right]
  simp_rw [hComm, ← integral_tsum_of_summable_integral_norm hF hSum]
  apply tsum_congr
  intro k
  have hReassoc (y : UnitTorus) : F k y = a k *
      torusOperatorModeFn 1 k x * (conj (torusOperatorModeFn 1 k y) * f y) := by
    simp only [F, mul_assoc]
  simp_rw [hReassoc, integral_const_mul, torusSmoothBasis_repr]

private theorem unitKernelBasis_repr_apply (j k : Grid 4) :
    (torusOperatorFourierBasis 1).repr ((torusOperatorFourierBasis 1) j) k =
      if k = j then 1 else 0 := by
  rw [HilbertBasis.repr_self, lp.coeFn_single, Pi.single_apply]

theorem eq_kernel {a : Grid 4 → ℂ} (ha : Summable (fun k => ‖a k‖))
    (V : UnitTorusOperator) (hV₀ : ∀ (u : UnitTorusL2) (k : Grid 4),
      (torusOperatorFourierBasis 1).repr (V u) k = a k * (torusOperatorFourierBasis 1).repr u k) :
    V = boundedIntegralKernelOperator (measurable_kernel ha)
      (tsum_nonneg fun k => norm_nonneg (a k))
      (kernel_norm_le ha) := by
  let e := torusOperatorFourierBasis 1
  let T : UnitTorusOperator := boundedIntegralKernelOperator (measurable_kernel ha)
      (tsum_nonneg fun k => norm_nonneg (a k))
      (kernel_norm_le ha)
  have hT (j : Grid 4) : T (e j) = (a j) • e j := by
    apply Lp.ext
    have hT' : ⇑(T (e j)) =ᵐ[(volume : Measure UnitTorus)]
        boundedIntegralKernelFn volume (kernel a) (e j) :=
      boundedIntegralKernelOperator_coe _ _ _ _
    have he : ⇑(e j) =ᵐ[(volume : Measure UnitTorus)] torusOperatorModeFn 1 j := by
      rw [show e j = torusOperatorMode 1 j from torusOperatorFourierBasis_apply j]
      exact torusOperatorMode_coe j
    filter_upwards [hT', Lp.coeFn_smul (a j) (e j), he] with x hx h2 h3
    rw [hx, h2, Pi.smul_apply, smul_eq_mul, h3]
    unfold boundedIntegralKernelFn
    rw [kernel_integral_apply ha, tsum_eq_single j]
    · rw [show (torusOperatorFourierBasis 1).repr (e j) j = 1 from by rw [show e j = (torusOperatorFourierBasis 1) j from rfl,
        unitKernelBasis_repr_apply, if_pos rfl], mul_one]
    · intro k hkj
      rw [show e j = (torusOperatorFourierBasis 1) j from rfl, unitKernelBasis_repr_apply, if_neg hkj, mul_zero]
  have hV (j : Grid 4) : V (e j) = (a j) • e j := by
    apply e.repr.injective
    ext k
    change e.repr (V (e j)) k = _
    rw [hV₀, map_smul]
    change a k * e.repr (e j) k =
      (a j) * e.repr (e j) k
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

theorem kernel_sub (a : Grid 4 → ℂ) (x y : UnitTorus) :
    kernel a (x,y) = kernel a (x - y,0) := by
  unfold kernel
  apply tsum_congr
  intro k
  have hZero : torusOperatorModeFn 1 k (0 : UnitTorus) = 1 := by
    simp [torusOperatorModeFn]
  rw [hZero, map_one, mul_one, torusOperatorModeFn_sub, unitCharacter_eq_conj_mode, mul_assoc]

/-- Translation invariance reduces both weighted kernel moments to a
single integral at the origin. -/
theorem kernel_second_moments (a : Grid 4 → ℂ) (x : UnitTorus) :
    (∫ y : UnitTorus, ‖kernel a (x,y)‖ * dist x y ^ 2) =
      (∫ z : UnitTorus, ‖kernel a (z,0)‖ * dist z 0 ^ 2) ∧
    (∫ y : UnitTorus, ‖kernel a (y,x)‖ * dist y x ^ 2) =
      (∫ z : UnitTorus, ‖kernel a (z,0)‖ * dist z 0 ^ 2) := by
  let F (z : UnitTorus) : ℝ := ‖kernel a (z,0)‖ * dist z 0 ^ 2
  let μ : Measure UnitTorus := volume
  have hDist (y z : UnitTorus) : dist (y - z) 0 = dist y z := by
    simpa only [sub_self] using dist_sub_right y z z
  constructor
  · have hEq (y : UnitTorus) : ‖kernel a (x,y)‖ * dist x y ^ 2 = F (x - y) := by
      simp only [F, hDist, kernel_sub a x y]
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
  · have hEq (y : UnitTorus) : ‖kernel a (y,x)‖ * dist y x ^ 2 = F ((-x) + y) := by
      rw [← sub_eq_neg_add]
      simp only [F, hDist, kernel_sub a y x]
    simp_rw [hEq]
    exact MeasurePreserving.integral_comp' (f := MeasurableEquiv.addLeft (-x)) (measurePreserving_add_left μ (-x)) F

theorem kernel_zero (a : Grid 4 → ℂ) (x : UnitTorus) :
    kernel a (x,0) = unitKernelSeries a x := by
  unfold kernel unitKernelSeries
  apply tsum_congr
  intro k
  have hZero : torusOperatorModeFn 1 k (0 : UnitTorus) = 1 := by simp [torusOperatorModeFn]
  rw [hZero,map_one,mul_one]

end Critical.Shield.Symbol
