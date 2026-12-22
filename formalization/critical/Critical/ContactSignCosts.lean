import Critical.ContactOriginGap
import Critical.ContactSignedMass

/-! Separating mass from spatial errors. For covariance the only
cost beyond the scalar variance is the integral of the sign defect.
The mean uses the analogous defect and a distance weight. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Contact
open PAM4D FixedMass MeasureTheory Modes Readout Stay Stay.Source.EndpointKernel
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 370000

variable {Ω : Type*} [MeasurableSpace Ω] {δ : ℝ} (y : Contact Ω δ)
  (Q : ProbabilityMeasure Ω) (b : Source Q y.d y.S)
  {c : ℝ} (hc : c ≤ 1/4) (ha : y.a = matrixHeat b.G b.cube)
  (h : Covariant Q y.unsmoothed)

def meanDeficit :=
  ∫ x : UnitTorus, let z := y.kernelAverage Q (by norm_num : (0:ℝ) ≤ 1/4) (0,x)
                   Source.meanWeight y.S x * ‖z‖ - z.re

include h in
theorem split_mean :
    Source.meanPrice (y.expected Q b) y.S = b.μ 0 + y.meanDeficit Q := by
  let V := y.expected Q b
  let f (x : UnitTorus) := V (0,x)
  have hv : Continuous V := y.expected_continuous Q b
  have hf : Continuous f := hv.comp (continuous_const.prodMk continuous_id)
  have hi := ((Source.continuous_meanWeight y.S).mul hf.norm).integrable_of_hasCompactSupport
    (μ := volume) (HasCompactSupport.of_compactSpace _)
  have hj : Integrable (fun x => (f x).re) := (Complex.continuous_re.comp hf).integrable_of_hasCompactSupport
    (μ := volume) (HasCompactSupport.of_compactSpace _)
  have hu : Integrable V endpointVolume := hv.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have h₀ : (∫ x, (f x).re) = b.μ 0 := by
    refine Eq.trans ?_ (y.signed_mean Q b)
    refine Eq.trans ?_ (show (∫ p, (V p).re ∂endpointVolume) = (∫ p, V p ∂endpointVolume).re from
      integral_re hu)
    apply (anchor_one (f := fun p => (V p).re) hu.re _).symm
    intro z p
    unfold V
    rw [y.expected_is_average Q b]
    exact congrArg Complex.re ((y.raw_stationary Q (by norm_num : (0:ℝ) ≤ 1/4) h).mean z p)
  rw [y.origin_mean_eq Q b h]
  unfold originMean meanDeficit
  rw [← y.expected_is_average Q b]
  change (∫ x, Source.meanWeight y.S x * ‖f x‖) = b.μ 0 +
    ∫ x, Source.meanWeight y.S x * ‖f x‖ - (f x).re
  rw [integral_sub hi hj,h₀]
  abel

include h ha

theorem mean_cost :
    Source.meanPrice (y.expected Q b) y.S ≤ |(y.mean Q 0 0).re| + y.meanDeficit Q := by
  rw [y.split_mean Q b h,← y.scalar_entry Q b ha,scalarMass,abs_mul,abs_of_pos (Real.exp_pos _)]
  exact add_le_add_right ((le_abs_self _).trans (le_mul_of_one_le_left (abs_nonneg _)
    (Real.one_le_exp_iff.mpr y.positive.le))) _

theorem pair_cost :
    (∫ p, ‖cov Q (y.density Q b hc) p‖ ∂endpointVolume.prod endpointVolume) ≤
      y.scalarVariance Q + pairDeficit Q (y.originDensity Q hc) := by
  rw [(y.density_stationary Q b hc h).signed_price (y.density_regular Q b hc),← y.origin_eq Q b hc]
  exact add_le_add_right (y.signed_cov_le Q b hc ha) _

end Critical.Trajectory.FirstContact.Contact
