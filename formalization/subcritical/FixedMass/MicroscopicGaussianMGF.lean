import FixedMass.QuadraticTightnessCovarianceLocalization
import FixedMass.RareGaussianLinear

/-! The exact scalar observables of the initial Gaussian branch of §5.1. -/

open Filter Function MeasureTheory PAM4D
open scoped BigOperators ContinuousMap FixedMass InnerProductSpace

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 850000

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Diagonal of the full tensor test, with all summands applied to
one realization of the noise. -/
def diagonalTensorTest {I : Type*} [Fintype I] (c : I → ℝ)
    (f k : I → C(UnitTorus, ℝ)) : C(UnitTorus, ℝ) :=
  ∑ i, c i • (f i * k i)

/-- The microscopic Gaussian field paired against a continuous
diagonal test. -/
def microscopicGaussianPairing (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (ε g : ℝ) (ψ : C(UnitTorus, ℝ)) (ω : Ω) : ℝ :=
  g * ∫ x, ψ x * (φ.sample W ε ω x).re

/-- The norm of the exact averaged white-noise test is at most the
diagonal L² norm. -/
theorem UnitTorusMollifier.norm_integral_smul_test_le (φ : UnitTorusMollifier)
    {ε : ℝ} (hε : 0 < ε) (ψ : C(UnitTorus, ℝ)) :
    ‖∫ x, ψ x • φ.test hε x‖ ≤ ‖ContinuousMap.toLp 2 (volume : Measure UnitTorus) ℝ ψ‖ := by
  letI : IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩
  rw [φ.integral_smul_test_eq_haarMollifiedScalarTest hε ψ]
  exact norm_haarMollifiedScalarTest_le volume (φ.pairingProfile hε) ψ
    (φ.pairingProfile_nonneg hε) (φ.pairingProfile_mass hε)

/-- The normalized log-mgf is exactly the squared norm of the averaged
diagonal test with the Gaussian variance coefficient. -/
theorem normalized_microscopicGaussianPairing_log_mgf (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {ε L z : ℝ} (hε : 0 < ε) (hL : 0 < L) (hz : 0 < z)
    (θ g : ℝ) (ψ : C(UnitTorus, ℝ)) :
    Real.log (∫ ω, Real.exp (θ * L * z * microscopicGaussianPairing φ W ε g ψ ω) ∂P) /
      (L * z ^ 2) = θ ^ 2 / 2 * (L * g ^ 2) * ‖∫ x, ψ x • φ.test hε x‖ ^ 2 := by
  have h := ae_integral_mollified_actual_noise_test W φ hε ψ
  have hExp : (fun ω ↦ Real.exp (θ * L * z * microscopicGaussianPairing φ W ε g ψ ω)) =ᵐ[P]
      fun ω ↦ Real.exp (θ * L * z * (g * W.evaluate (∫ x, ψ x • φ.test hε x) ω)) :=
    h.mono fun ω hω ↦ by simp only [microscopicGaussianPairing, hω]
  rw [integral_congr_ae hExp]
  exact normalized_whiteNoise_eval_log_mgf W _ hL hz θ g

/-- The initial branch bound in terms of the complete diagonal of a
finite collection of tensor tests. -/
theorem normalized_microscopicGaussianPairing_diagonalTensor_log_mgf_le
    {I : Type*} [Fintype I] (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {ε z : ℝ} (hε : 0 < ε) (hε₁ : ε < 1) (hz : 0 < z) (θ strength : ℝ)
    (c : I → ℝ) (f k : I → C(UnitTorus, ℝ)) :
    let g := coupling strength ε
    let L := logCutoff ε
    let ψ := diagonalTensorTest c f k
    Real.log (∫ ω, Real.exp (θ * L * z * microscopicGaussianPairing φ W ε g ψ ω) ∂P) /
      (L * z ^ 2) ≤ θ ^ 2 / 2 * strength ^ 2 *
        ‖ContinuousMap.toLp 2 (volume : Measure UnitTorus) ℝ ψ‖ ^ 2 := by
  intro g L ψ
  have hL : 0 < L := logCutoff_pos hε hε₁
  rw [normalized_microscopicGaussianPairing_log_mgf φ W hε hL hz]
  have hG : L * g ^ 2 = strength ^ 2 := by
    rw [show g = strength / Real.sqrt L from rfl, div_pow, Real.sq_sqrt hL.le]
    field_simp [hL.ne']
  rw [hG]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    (φ.norm_integral_smul_test_le hε ψ) 2) (by positivity)

/-- Exact covariance of two actual Gaussian diagonal tests. In
particular the finite tensor sum retains the cross terms between
different heat-time pairs. -/
theorem integral_microscopicGaussianPairing_mul (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {ε : ℝ} (hε : 0 < ε) (g : ℝ) (ψ χ : C(UnitTorus, ℝ)) :
    (∫ ω, microscopicGaussianPairing φ W ε g ψ ω *
      microscopicGaussianPairing φ W ε g χ ω ∂P) = g ^ 2 *
        ⟪(∫ x, ψ x • φ.test hε x), (∫ x, χ x • φ.test hε x)⟫_ℝ := by
  let F := ∫ x, ψ x • φ.test hε x
  let G := ∫ x, χ x • φ.test hε x
  have h : (fun ω ↦ microscopicGaussianPairing φ W ε g ψ ω *
        microscopicGaussianPairing φ W ε g χ ω) =ᵐ[P]
      fun ω ↦ g ^ 2 * (W.evaluate F ω * W.evaluate G ω) := by
    filter_upwards [ae_integral_mollified_actual_noise_test W φ hε ψ,
      ae_integral_mollified_actual_noise_test W φ hε χ] with ω hψ hχ
    simp only [microscopicGaussianPairing, hψ, hχ, F, G]
    ring
  rw [integral_congr_ae h, integral_const_mul, W.integral_noise_product]

end FixedMass
