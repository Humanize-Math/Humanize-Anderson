import Critical.LoopProjection
import Critical.OuterWick

/-! Identification of the covariance factor of both lattice sums
with the actual Gaussian variances on the given noise space. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 146000
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff) (k : Grid 4)
local notation "μ" => (P : Measure Ω)
open TwoLoop.Return

theorem noise_component (b : Bool) :
    (fun ω => modeComponentValue b (ξ φ W i k ω)) =ᵐ[μ]
      W.evaluate (averaged φ k i.positive b) := by
  filter_upwards [ae_integral_mollified_actual_noise_test W φ i.positive
    (unitTorusMicroscopicModeTest k 0 b)] with ω hω
  have he := normalized_microscopicModeComponent_eq_integral φ W i.ε
    (g := 1) one_ne_zero k 0 b ω
  simp only [Complex.ofReal_one,inv_one,one_mul,one_smul] at he
  exact he.trans hω

theorem noise_component_second (b : Bool) :
    let F (ω : Ω) := modeComponentValue b (ξ φ W i k ω)^2
    Integrable F μ ∧ (∫ ω, F ω ∂μ) = ‖averaged φ k i.positive b‖^2 := by
  intro F
  let a := averaged φ k i.positive b
  have he : F =ᵐ[μ] fun ω => W.evaluate a ω ^2 := (noise_component φ W i k b).fun_comp (· ^ (2:ℕ))
  have hi : Integrable (fun ω => W.evaluate a ω ^2) μ := by
    simpa [sq_abs] using W.integrable_even_abs a 1
  refine ⟨hi.congr he.symm,?_⟩
  rw [integral_congr_ae he,← real_inner_self_eq_norm_sq]
  simpa only [sq] using W.integral_noise_product a a

theorem noise_power : power P (noise φ W i) k = covariance φ i.ε k := by
  have hr := noise_component_second φ W i k false
  have hi := noise_component_second φ W i k true
  unfold power
  simp_rw [HilbertBasis.repr_apply_apply,torusOperatorFourierBasis_apply]
  change (∫ ω, ‖ξ φ W i k ω‖^2 ∂μ) = _
  simp_rw [split_sq]
  rw [integral_add hr.1 hi.1,hr.2,hi.2,averaged_power]

theorem contracted_noise (j : Grid 4) :
    rawCov φ W i (-k) j =
      (covariance φ i.ε k : ℂ) * (if k = j then 1 else 0 : ℂ) := by
  rw [diagonal_cov,noise_power]

end Critical.Trajectory.FirstContact.Outer
