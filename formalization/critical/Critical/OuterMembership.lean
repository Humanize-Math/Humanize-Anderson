import Critical.OuterChaosTransfer
import Critical.OuterQuadratic

/-!
# Degree of the actual outer correctors

For each Fourier coordinate, the two real components of the mollified
noise are observations of the original white noise. All coordinates
can be replaced simultaneously on one conull set. The deterministic
envelope for the quadratic convolution gives convergence of second
moments after an arbitrary deterministic subtraction.
-/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 140000

variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) (i : Cutoff)
  (G : KineticMatrix) (hG : matrixCube G (1/8))
local notation "a" => physical φ W i G hG
local notation "μ" => (P : Measure Ω)

private def observation (j : Grid 4) (b : Bool) : RealTorusL2 :=
  ∫ z, unitTorusMicroscopicModeTest j 0 b z • φ.test i.positive z

private theorem component_ae (j : Grid 4) (b : Bool) :
    (fun x => modeComponentValue b (ξ φ W i j x)) =ᵐ[μ]
      W.evaluate (observation φ i j b) := by
  filter_upwards [ae_integral_mollified_actual_noise_test W φ i.positive
    (unitTorusMicroscopicModeTest j 0 b)] with x hx
  have he := normalized_microscopicModeComponent_eq_integral φ W i.ε
    (by norm_num : (1:ℝ) ≠ 0) j 0 b x
  simp only [Complex.ofReal_one,one_smul,inv_one,one_mul] at he
  exact he.trans hx

private def linearMode (j : Grid 4) (x : Ω) : ℂ :=
  (W.evaluate (observation φ i j false) x:ℂ) +
    Complex.I * (W.evaluate (observation φ i j true) x:ℂ)

private theorem modes_ae :
    ∀ᵐ x ∂μ, ∀ j, linearMode φ W i j x = ξ φ W i j x := by
  refine ae_all_iff.mpr fun j => ?_
  filter_upwards [component_ae φ W i j false,component_ae φ W i j true] with x hr hi
  simp only [linearMode,← hr,← hi,modeComponentValue,if_true,Bool.false_eq_true,if_false]
  rw [mul_comm,Complex.re_add_im]

private theorem linear_mem (j) : linearMode φ W i j ∈ chaos W :=
  (chaos W).add_mem (chaos_linear W (observation φ i j false))
    ((chaos W).smul_mem Complex.I (chaos_linear W (observation φ i j true)))

private theorem pair_mem (j k) :
    (fun x => linearMode φ W i j x * linearMode φ W i k x) ∈ chaos W := by
  have hp (b c) := chaos_pair W (observation φ i j b) (observation φ i k c)
  have ht := (chaos W).add_mem ((chaos W).add_mem (hp false false)
    ((chaos W).smul_mem Complex.I (hp false true))) ((chaos W).add_mem
    ((chaos W).smul_mem Complex.I (hp true false))
    ((chaos W).smul_mem (Complex.I^2) (hp true true)))
  convert ht using 1
  funext x
  simp only [linearMode,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem v_chaos : ClosedChaos W (fun x => ((a).v x : UnitTorusL2)) := by
  intro l
  have hs : ClosedScalar W (ξ φ W i l) := ClosedScalar.of_ae (linear_mem φ W i l)
    ((modes_ae φ W i).mono fun _ hx => (hx l).symm)
  have he (x : Ω) : (torusOperatorFourierBasis 1).repr ((a).v x : UnitTorusL2) l =
      ((a).coeff l:ℂ) * ξ φ W i l x := by
    rw [Setup.v,← Setup.kernelOp_eq,Setup.kernelOp_repr,HilbertBasis.repr_apply_apply,
      torusOperatorFourierBasis_apply]
    rfl
  simp_rw [he]
  exact hs.smul _

private theorem shifted_chaos (l : Grid 4) (z : ℂ) :
    ClosedScalar W (fun x => quadratic φ W i G hG l x - z) := by
  obtain ⟨s,hs⟩ := (atTop : Filter (Finset (Grid 4))).exists_seq_tendsto
  let Y (j : Grid 4) (x : Ω) := linearMode φ W i j x * linearMode φ W i (l-j) x
  let F (n : ℕ) (x : Ω) := (∑ j ∈ s n, ((a).coeff j:ℂ) * Y j x) - z
  have hf (n) : F n ∈ chaos W :=
    (chaos W).sub_mem (chaos_sum W (s n) (fun j => ((a).coeff j:ℂ)) Y
      (fun j _ => pair_mem φ W i j (l-j))) (chaos_const W z)
  have hi : Integrable (fun x => 2 * (envelope φ W i G hG x ^ 2 + ‖z‖^2)) μ :=
    ((envelope_integrable φ W i G hG 2).add (integrable_const (‖z‖^2))).const_mul 2
  refine ClosedScalar.of_dominated hf ?_ hi ?_
  · filter_upwards [modes_ae φ W i] with x hx
    have ht : Tendsto (fun t : Finset (Grid 4) => ∑ j ∈ t, ((a).coeff j:ℂ) * monomial φ W i l j x)
        atTop (𝓝 (quadratic φ W i G hG l x)) := quadratic_series φ W i G hG l x
    have hu : Tendsto (fun n => ∑ j ∈ s n, ((a).coeff j:ℂ) * monomial φ W i l j x)
        atTop (𝓝 (quadratic φ W i G hG l x)) := ht.comp hs
    simpa only [F,Y,hx,monomial] using hu.sub_const z
  · intro n
    filter_upwards [modes_ae φ W i] with x hx
    have hh := quadratic_partial φ W i G hG l x (s n)
    have hm : ‖F n x‖ ≤ envelope φ W i G hG x + ‖z‖ := by
      simp only [F,Y,hx]
      exact (norm_sub_le _ _).trans (add_le_add_right hh _)
    refine (pow_le_pow_left₀ (norm_nonneg _) hm 2).trans ?_
    nlinarith only [sq_nonneg (envelope φ W i G hG x - ‖z‖)]

theorem w_chaos (I : ℝ) : ClosedChaos W (fun x => ((a).w I x : UnitTorusL2)) := by
  intro l
  let z := (I:ℂ) * ⟪torusOperatorMode 1 l,oneMode⟫_ℂ
  have he (x : Ω) : (torusOperatorFourierBasis 1).repr ((a).w I x : UnitTorusL2) l =
      ((a).coeff l:ℂ) * (quadratic φ W i G hG l x - z) := by
    rw [Setup.w,← Setup.kernelOp_eq,Setup.kernelOp_repr,HilbertBasis.repr_apply_apply,
      torusOperatorFourierBasis_apply,Setup.centered,inner_sub_right,inner_smul_right]
    rfl
  simp_rw [he]
  exact (shifted_chaos φ W i G hG l z).smul _

end Critical.Trajectory.FirstContact.Outer
