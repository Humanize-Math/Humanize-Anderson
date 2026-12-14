import FixedMass.DistributionLaw
import FixedMass.PhysicalInverseGaussian
import FixedMass.RareGaussianLinear

/-! Orthogonal Gaussian coordinates for the actual mollified field,
including directions supported in a local cube. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped ContinuousMap FixedMass InnerProductSpace NNReal

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

def UnitTorusMollifier.test (φ : UnitTorusMollifier) {ε : ℝ} (hε : 0 < ε)
    (x : UnitTorus) : RealTorusL2 :=
  microscopicNoiseTest hε φ.radius_nonneg φ.smooth.continuous.measurable φ.support φ.bounded x

theorem UnitTorusMollifier.continuous_test (φ : UnitTorusMollifier) {ε : ℝ} (hε : 0 < ε) :
    Continuous (φ.test hε) := by
  have hD : ContDiff ℝ 1 (realMollifierDilation4 ε φ.φ) :=
    contDiff_const.mul ((φ.smooth.of_le (by simp)).comp (contDiff_const.smul contDiff_id))
  have hSupport := realMollifierDilation4_support hε φ.support
  have hCompact : HasCompactSupport (realMollifierDilation4 ε φ.φ) := by
    apply HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : Coordinates 4) (ε * φ.radius))
    intro z hz
    apply Metric.mem_closedBall.mpr
    rw [dist_zero_right]
    exact le_of_not_gt fun h ↦ hz (hSupport z h)
  let d := mul_nonneg hε.le φ.radius_nonneg
  obtain ⟨K, hK⟩ := periodizedTorusRealMollifier_lipschitz le_rfl d hD hCompact hSupport
  have h : LipschitzWith K (φ.test hε) := by
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro x y
    rw [dist_eq_norm]
    simpa only [one_pow, mul_one] using mollifierNoiseTest_lipschitz_bound
      (torusRealMollifier_measurable le_rfl d hD.continuous.measurable hSupport)
      (torusRealMollifier_abs_le le_rfl d hSupport (realMollifierDilation4_abs_bound hε φ.bounded))
      hK x y
  exact h.continuous

/-- The response of the actual mollifier to a deterministic
Cameron–Martin direction. -/
def UnitTorusMollifier.coordinateProfile (φ : UnitTorusMollifier) {ε : ℝ} (hε : 0 < ε)
    (c : RealTorusL2) : C(UnitTorus, ℂ) :=
  ⟨fun x ↦ (⟪c, φ.test hε x⟫_ℝ : ℂ),
    Complex.continuous_ofReal.comp (continuous_const.inner (φ.continuous_test hε))⟩

theorem UnitTorusMollifier.coordinateProfile_re_eq (φ : UnitTorusMollifier)
    {ε : ℝ} (hε : 0 < ε) (c : RealTorusL2) (x : UnitTorus) :
    (φ.coordinateProfile hε c x).re =
      ∫ y, c y * torusRealMollifier 1 (realMollifierDilation4 ε φ.φ) (x - y) := by
  change ⟪c, φ.test hε x⟫_ℝ = _
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [microscopicNoiseTest_coe hε φ.radius_nonneg φ.smooth.continuous.measurable
      φ.support φ.bounded x] with y hy
  simp [UnitTorusMollifier.test, hy, real_inner_comm, mul_comm]

/-- If the white noise is translated by `s • c`, this coordinate is
translated by `s` for every nonzero direction `c`. -/
def dualGaussianDirection (c : RealTorusL2) : RealTorusL2 :=
  (‖c‖ ^ 2)⁻¹ • c

private theorem sq_norm_dualGaussianDirection (c : RealTorusL2) (hc : c ≠ 0) :
    ‖dualGaussianDirection c‖ ^ 2 = (‖c‖ ^ 2)⁻¹ := by
  rw [dualGaussianDirection, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr hc
  field_simp
  ring

private theorem ae_whiteNoise_evaluate_real_smul_local
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) (a : ℝ) (c : RealTorusL2) :
    (fun ω ↦ a * W.evaluate c ω) =ᵐ[P] W.evaluate (a • c) := by
  have h := W.linearIsometry_coeFn (a • c)
  rw [map_smul] at h
  filter_upwards [h, Lp.coeFn_smul a (W.linearIsometry c), W.linearIsometry_coeFn c]
    with ω hs hsmul hf
  simpa only [hsmul, Pi.smul_apply, hf, smul_eq_mul] using hs

def UnitTorusMollifier.coordinateRemainder (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) {ε : ℝ} (hε : 0 < ε)
    (c : RealTorusL2) (ω : Ω) : C(UnitTorus, ℂ) :=
  φ.sample W ε ω - (W.evaluate (dualGaussianDirection c) ω : ℂ) • φ.coordinateProfile hε c

theorem UnitTorusMollifier.measurable_coordinateRemainder (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) {ε : ℝ} (hε : 0 < ε)
    (c : RealTorusL2) : Measurable (φ.coordinateRemainder W hε c) :=
  (φ.measurable_sample W ε).sub
    ((Complex.continuous_ofReal.measurable.comp (W.measurable_evaluate _)).smul measurable_const)

theorem UnitTorusMollifier.coordinateRemainder_add (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) {ε : ℝ} (hε : 0 < ε)
    (c : RealTorusL2) (ω : Ω) :
    φ.coordinateRemainder W hε c ω +
      (W.evaluate (dualGaussianDirection c) ω : ℂ) • φ.coordinateProfile hε c =
        φ.sample W ε ω := sub_add_cancel _ _

/-- The actual sample splits into its independent continuous remainder
and its localized Gaussian coordinate of variance (|c|^{-2}). -/
theorem UnitTorusMollifier.coordinateRemainder_prod [IsProbabilityMeasure P]
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {ε : ℝ} (hε : 0 < ε) (c : RealTorusL2) (hc : c ≠ 0) :
    P.map (fun ω ↦ (φ.coordinateRemainder W hε c ω,
      W.evaluate (dualGaussianDirection c) ω)) =
      (P.map (φ.coordinateRemainder W hε c)).prod
        (gaussianReal 0 ((‖c‖ ^ 2)⁻¹).toNNReal) := by
  let e := dualGaussianDirection c
  let f (x : UnitTorus) := φ.test hε x - ⟪c, φ.test hε x⟫_ℝ • e
  have hVer (x : UnitTorus) :
      (fun ω ↦ φ.coordinateRemainder W hε c ω x) =ᵐ[P]
        fun ω ↦ (W.evaluate (f x) ω : ℂ) := by
    filter_upwards [φ.sample_ae W hε x,
      ae_whiteNoise_evaluate_real_smul_local W (⟪c, φ.test hε x⟫_ℝ) e,
      W.ae_evaluate_sub (φ.test hε x) (⟪c, φ.test hε x⟫_ℝ • e)] with ω hSample hSmul hSub
    change φ.sample W ε ω x = (W.evaluate (φ.test hε x) ω : ℂ) at hSample
    rw [UnitTorusMollifier.coordinateRemainder, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
      hSample]
    change (W.evaluate (φ.test hε x) ω : ℂ) -
        (W.evaluate e ω : ℂ) * (⟪c, φ.test hε x⟫_ℝ : ℂ) = _
    rw [mul_comm, ← Complex.ofReal_mul, hSmul, ← Complex.ofReal_sub, hSub]
  have hOrth (x : UnitTorus) : ⟪f x, e⟫_ℝ = 0 := by
    change ⟪φ.test hε x - ⟪c, φ.test hε x⟫_ℝ • e, e⟫_ℝ = 0
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      sq_norm_dualGaussianDirection c hc]
    rw [show e = (‖c‖ ^ 2)⁻¹ • c from rfl, real_inner_smul_right, real_inner_comm]
    ring
  have h := whiteNoise_orthogonal_continuous_prod W e f (φ.coordinateRemainder W hε c)
    (φ.measurable_coordinateRemainder W hε c) hVer hOrth
  rw [whiteNoise_eval_gaussianLaw, sq_norm_dualGaussianDirection c hc] at h
  exact h

end FixedMass
