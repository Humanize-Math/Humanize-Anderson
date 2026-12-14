import FixedMass.PhysicalTruncation
import FixedMass.MassShift
import FixedMass.QuadraticTightnessCovarianceLocalization
import PAM4D.NoiseContinuousVersion
import PAM4D.ConstantNoiseMode
import PAM4D.UVNoiseDilation

/-! The leading, unclipped Gaussian contribution to the initial
constant-mode covariance in v9, §4.2. -/

open Filter Function MeasureTheory PAM4D
open scoped ContinuousMap FixedMass InnerProductSpace

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private theorem torusConstantNoiseTest_eq_unitConstantMode :
    torusConstantNoiseTest 1 = unitConstantMode := by
  apply Lp.ext
  have h : ⇑(torusConstantNoiseTest 1) =ᵐ[(volume : Measure UnitTorus)] fun _ ↦ 1 := by
    simpa only [inv_one, one_pow] using (torusConstantNoiseTest_coe (L := 1))
  exact h.trans unitConstantMode_coe.symm

set_option maxHeartbeats 850000 in
theorem UnitTorusMollifier.integrable_one_add_sample_norm_pow (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) {ε : ℝ} (hε : 0 < ε) (p : ℕ) :
    Integrable (fun ω ↦ (1 + ‖φ.sample W ε ω‖)^p) P := by
  let ψ := realMollifierDilation4 ε φ.φ
  have hcψ := realMollifierDilation4_hasCompactSupport hε φ.hasCompactSupport
  have hSupp := realMollifierDilation4_support hε φ.support
  have hBd := realMollifierDilation4_abs_bound hε φ.bounded
  have hSmooth : ContDiff ℝ 1 ψ := by
    unfold ψ realMollifierDilation4
    have hφ : ContDiff ℝ 1 φ.φ := φ.smooth.of_le (by simp)
    exact contDiff_const.mul (hφ.comp (contDiff_const_smul ε⁻¹))
  obtain ⟨A,_,_,hVersion,hMom⟩ := exists_periodizedWhiteNoiseSampleMoments (L := 1) le_rfl
    (mul_nonneg hε.le φ.radius_nonneg) W hSmooth hcψ hSupp hBd
  have hEq : φ.sample W ε =ᵐ[P] A := continuousSample_ae_eq fun x ↦
    (φ.sample_ae W hε x).trans (hVersion x).symm
  exact (hMom p).congr (hEq.symm.mono fun _ h ↦ congrArg (fun z : C(UnitTorus, ℂ) ↦ (1 + ‖z‖)^p) h)

set_option maxHeartbeats 850000 in
theorem UnitTorusMollifier.sample_integral_ae_eq_constant (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) {ε : ℝ} (hε : 0 < ε) :
    (fun ω ↦ ∫ x, (φ.sample W ε ω x).re) =ᵐ[P] W.evaluate unitConstantMode := by
  simpa only [torusConstantNoiseTest_eq_unitConstantMode] using
    ae_integral_mollified_actual_noise_eq_constant W φ hε

theorem UnitTorusMollifier.initial_linear_zeroMode_moments (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) {ε : ℝ} (hε : 0 < ε) (g : ℝ) :
    let X (ω : Ω) := ∫ x, g * (φ.sample W ε ω x).re
    (∫ ω, X ω ∂P) = 0 ∧ (∫ ω, (X ω)^2 ∂P) = g^2 := by
  intro X
  have hEq : X =ᵐ[P] fun ω ↦ g * W.evaluate unitConstantMode ω := by
    filter_upwards [φ.sample_integral_ae_eq_constant W hε] with ω hω
    change (∫ x, g * (φ.sample W ε ω x).re) = _
    rw [integral_const_mul, hω]
  have hMean : (∫ ω, W.evaluate unitConstantMode ω ∂P) = 0 := by
    simpa only [Finset.prod_empty, mul_one, Finset.sum_empty] using
      W.integral_marked_product unitConstantMode (fun _ : Fin 1 ↦ unitConstantMode) ∅
  have hCov : (∫ ω, (W.evaluate unitConstantMode ω)^2 ∂P) = 1 := by
    rw [show (∫ ω, (W.evaluate unitConstantMode ω)^2 ∂P) =
      ∫ ω, W.evaluate unitConstantMode ω * W.evaluate unitConstantMode ω ∂P by simp only [pow_two],
      W.integral_noise_product, ← torusConstantNoiseTest_eq_unitConstantMode]
    exact torusConstantNoiseTest_inner_self
  constructor
  · rw [integral_congr_ae hEq,integral_const_mul,hMean,mul_zero]
  · rw [integral_congr_ae (hEq.pow_const 2)]
    simp_rw [mul_pow]
    rw [integral_const_mul,hCov,mul_one]

end FixedMass
