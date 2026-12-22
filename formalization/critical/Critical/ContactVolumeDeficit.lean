import Critical.ContactVolumeMean
import Critical.ContactVolumeTotal
import Critical.ContactOriginBounds

/-! The two low-order endpoint integrals suffice for the mean and
the pair. No weight, derivative or pointwise sign condition is used. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Contact
open PAM4D FixedMass MeasureTheory Modes Readout Stay Stay.Source.EndpointKernel
open HeatBudget Shield.Alarm.Mass.Force
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {δ g U : ℝ} (y : Contact Ω δ)
  (Q : ProbabilityMeasure Ω) (b : Source Q y.d y.S)
  (ha : y.a = matrixHeat b.G b.cube) (h : Covariant Q y.unsmoothed)
  (hc : Controlled y.field)

local notation "μ" => (Q : Measure Ω)
local notation "ρ" => (endpointVolume.prod endpointVolume)


open ShortTest.ShortAt

include h in
theorem mean_twice :
    y.meanDeficit Q ≤ 2*Source.meanPrice (y.expected Q b) y.S := by
  let V := y.expected Q b
  let f (z : Edge) := Source.meanWeight y.S (z.2-z.1) * ‖V z‖
  have hv : Continuous V := y.expected_continuous Q b
  have hf : Continuous f :=
    ((Source.continuous_meanWeight _).comp (continuous_snd.sub continuous_fst)).mul hv.norm
  have hi : Integrable V endpointVolume := hv.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hj : Integrable f endpointVolume := hf.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hh : |b.μ 0| ≤ Source.meanPrice V y.S := by
    rw [← y.signed_mean Q b]
    exact (Complex.abs_re_le_norm _).trans ((norm_integral_le_integral_norm _).trans
      (integral_mono hi.norm hj (fun z => le_mul_of_one_le_left (norm_nonneg _)
        (Source.one_le_meanWeight y.positive _))))
  unfold V at hh
  linarith only [y.split_mean Q b h,hh,neg_le_abs (b.μ 0)]

include ha h hc in
theorem mean_payment (hg : 0 < g) (hu : 0 ≤ U) (hr : y.Rapid U)
    (hw : 2*(g^(125/64:ℝ) + g^(127/64:ℝ)*(32*U)) ≤ g^(31/16:ℝ))
    (hm : y.S * (∫ z, ‖tensor (I := Fin 1) μ y.field (-y.s) z‖) ≤ g^(63/32:ℝ)) :
    y.meanDeficit Q ≤ g^(31/16:ℝ) := by
  let w := Real.sqrt y.S
  have hp := Real.sqrt_pos.mpr y.positive
  have hi : (∫ p, ‖y.expected Q b p‖ ∂endpointVolume) ≤ g^(63/32:ℝ) := by
    rw [y.expected_is_average Q b]
    exact (y.physical_mean b.cube ha Q hc).trans hm
  have hb (p : Edge) :
      ‖y.expected Q b p‖ ≤ U/w^4 * decay w 16 p.1 p.2 ^ 129 := by
    rw [y.expected_is_average Q b,kernelAverage]
    exact (norm_integral_le_of_norm_le
      (integrable_const (U/w^4 * decay w 16 p.1 p.2 ^ 129)) (.of_forall fun z => hr z p)).trans_eq
      (by simp)
  have hh := Source.weighted_mean hp hg hu (y.expected_continuous Q b) hb hi
  rw [Real.sq_sqrt y.positive.le] at hh
  exact (y.mean_twice Q b h).trans ((mul_le_mul_of_nonneg_left hh (by norm_num)).trans hw)

end Critical.Trajectory.FirstContact.Contact
