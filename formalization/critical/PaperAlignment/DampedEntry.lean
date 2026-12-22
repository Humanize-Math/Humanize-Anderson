import Critical.RecordContour
import Critical.AnnulusObserved

/-! The complex detector of §T:tests on the closed upper half plane. -/
noncomputable section
namespace Critical.Shield.Method.Vary.Lens.Scalar
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance scalarFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 440000
variable {Ω : Type} [MeasurableSpace Ω] {β σ : ℝ} (f : UnitTorusL2)

def kernel (z : ℂ) := (1 - Complex.I*z)⁻¹

theorem denom (z : ℂ) : 1 + z.im ≤ ‖1 - Complex.I*z‖ := by
  refine le_trans ?_ (Complex.re_le_norm _)
  simp [Complex.mul_re]

theorem regular {z : ℂ} (hz : 0 ≤ z.im) : (1 - Complex.I*z) ≠ 0 :=
  norm_pos_iff.mp ((by positivity : 0 < 1+z.im).trans_le (denom z))

theorem kernel_le {z : ℂ} (hz : 0 ≤ z.im) : ‖kernel z‖ ≤ 1 := by
  rw [kernel,norm_inv]
  exact inv_le_one_of_one_le₀ ((le_add_of_nonneg_right hz).trans (denom _))

theorem kernel_deriv {z : ℂ} (hz : 0 ≤ z.im) :
    HasDerivAt kernel (Complex.I / (1 - Complex.I*z)^2) z := by
  simpa [kernel] using (((hasDerivAt_id' z).const_mul Complex.I).const_sub 1).inv (regular hz)

theorem kernel_deriv_bound {z : ℂ} (hz : 0 ≤ z.im) :
    ‖deriv kernel z‖ ≤ 1 / (1+z.im)^2 := by
  rw [(kernel_deriv hz).deriv,norm_div,Complex.norm_I,norm_pow]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) (denom z) 2)

theorem difference {z w : ℂ} (hz : 0 ≤ z.im) (hw : 0 ≤ w.im) :
    |Trajectory.FirstContact.H z - Trajectory.FirstContact.H w| ≤ ‖z-w‖ := by
  change |(kernel z).re - (kernel w).re| ≤ _
  rw [← Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans ?_
  have he : kernel z - kernel w = kernel z * (Complex.I*(z-w)) * kernel w := by
    have h₁ := regular hz
    have h₂ := regular hw
    unfold kernel
    field_simp
    ring
  rw [he,norm_mul,norm_mul,norm_mul,Complex.norm_I,one_mul]
  exact (mul_le_of_le_one_right (by positivity) (kernel_le hw)).trans
    (mul_le_of_le_one_left (norm_nonneg _) (kernel_le hz))

def entry : Operator →L[ℝ] ℂ :=
  ((innerSL ℂ f).comp (ContinuousLinearMap.apply ℂ UnitTorusL2 f)).restrictScalars ℝ

theorem entry_apply (R : Operator) : entry f R = ⟪f,R f⟫_ℂ := rfl

theorem entry_norm (R : Operator) : ‖entry f R‖ ≤ ‖f‖^2 * ‖R‖ :=
  (norm_inner_le_norm f (R f)).trans ((mul_le_mul_of_nonneg_left (R.le_opNorm f)
    (norm_nonneg f)).trans_eq (by ring))

theorem upper (d : Sample Ω) (z : Ω) (hs : 0 < σ) :
    0 ≤ (entry f (d.atDamping σ z)).im := by
  have he : (entry f (d.atDamping σ z)).im = σ * ‖d.atDamping σ z f‖^2 := by
    simpa [entry_apply] using RecordContour.inner_im (d.atDamping_spec σ hs z) f
  rw [he]
  positivity

end Critical.Shield.Method.Vary.Lens.Scalar
