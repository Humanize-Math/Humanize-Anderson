import Critical.ContactOriginPrice

/-! Integrating the signed covariance costs just the variance of
the scalar mode. Removing a part of the heat reduces its damping
from exp(-S) to exp(-(1-2c)S), which is still at most one. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Contact
open PAM4D FixedMass MeasureTheory Modes Readout Stay Stay.Source.EndpointKernel RealAxis RealAxis.HeatSymbol
open scoped FixedMass ComplexConjugate InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 370000

variable {Ω : Type*} [MeasurableSpace Ω] {δ : ℝ} (y : Contact Ω δ)
  (Q : ProbabilityMeasure Ω) (b : Source Q y.d y.S)
  {c : ℝ} (hc : c ≤ 1/4) (ha : y.a = matrixHeat b.G b.cube)

theorem constant_wave (x : UnitTorus) : torusOperatorModeFn 1 0 x = 1 := by
  simp [torusOperatorModeFn]

theorem signed_mean : (∫ p, y.expected Q b p ∂endpointVolume).re = b.μ 0 := by
  rw [y.expected_formula Q b 0]
  simp only [constant_wave,map_one,one_mul,endpointVolume]

def scalarVariance :=
  ∫ ω, ‖y.fieldEntry 0 0 ω - y.mean Q 0 0‖^2 ∂(Q : Measure Ω)

include ha

theorem signed_pair_entry (ω : Ω) :
    (∫ p, y.density Q b hc ω p ∂endpointVolume) =
      (Real.exp ((2*c-1)*y.S):ℂ) * (y.fieldEntry 0 0 ω - y.mean Q 0 0) := by
  have he := (y.coefficient Q b hc ha 0 0 ω).symm.trans (y.centered_entry Q b 0 0 ω)
  have hz : matrixSymbol b.G 0 = 1 := by
    simp [matrixSymbol,matrixForm,periodicFrequency,gridPoint]
  have hw : y.a.ω 0 = 1 := by rw [ha]; exact hz
  simp only [Stay.Source.EndpointKernel.leg,constant_wave,map_one,one_mul,mul_one,
    pairWeight,hz,integral_const_mul,leg,hw,freeHeatSymbol,← Real.exp_add] at he
  refine mul_left_cancel₀ (show (Real.exp (-c*y.S + -c*y.S) : ℂ) ≠ 0 from
    Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne') ?_
  rw [he,← mul_assoc,← Complex.ofReal_mul,← Real.exp_add]
  congr 3
  ring

theorem signed_covariance :
    (∫ z, cov Q (y.density Q b hc) z ∂endpointVolume.prod endpointVolume).re =
    Real.exp ((2*c-1)*y.S)^2 * y.scalarVariance Q := by
  have hi := (y.density_regular Q b hc).covariance
  let V := y.density Q b hc
  have he : (∫ z, cov Q V z ∂endpointVolume.prod endpointVolume) =
      (↑(Real.exp ((2*c-1)*y.S)^2 * y.scalarVariance Q) : ℂ) := by
    unfold cov
    rw [← integral_integral_swap hi,scalarVariance,← integral_const_mul,← integral_complex_ofReal]
    refine integral_congr_ae (.of_forall fun ω => ?_)
    change (∫ z, conj (V ω z.1) * V ω z.2 ∂endpointVolume.prod endpointVolume) = _
    rw [integral_prod_mul (fun p => conj (V ω p)) (V ω),integral_conj,Complex.conj_mul']
    unfold V
    rw [y.signed_pair_entry Q b hc ha,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le,← Complex.ofReal_pow,mul_pow]
  exact (congrArg Complex.re he).trans (Complex.ofReal_re _)

theorem signed_cov_le :
    (∫ z, cov Q (y.density Q b hc) z ∂endpointVolume.prod endpointVolume).re ≤
      y.scalarVariance Q := by
  rw [y.signed_covariance Q b hc ha]
  have he := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (by linarith : 2*c - 1 ≤ 0) y.positive.le)
  exact mul_le_of_le_one_left (integral_nonneg (fun _ => sq_nonneg _))
    (pow_le_one₀ (Real.exp_pos _).le he)

end Critical.Trajectory.FirstContact.Contact
