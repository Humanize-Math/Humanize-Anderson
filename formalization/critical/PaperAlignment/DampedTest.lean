import PaperAlignment.DampedEntry

/-! Composition and first derivative estimates, with no truncation of the vector. -/
noncomputable section
namespace Critical.Shield.Method.Vary.Lens.Scalar
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance scalarTestFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 440000
variable {Ω : Type} [MeasurableSpace Ω] {β σ : ℝ} (f : UnitTorusL2)

def test (f : UnitTorusL2) (R : Operator) := Trajectory.FirstContact.H (entry f R)

variable {R S : Operator} (hR : 0 ≤ (entry f R).im)
include hR

theorem test_bound : ‖test f R‖ ≤ 1 := (H_bounds _ hR).2.1

theorem test_lip (hS : 0 ≤ (entry f S).im) :
    dist (test f R) (test f S) ≤ ‖f‖^2 * dist R S := by
  rw [Real.dist_eq,dist_eq_norm]
  exact (difference hR hS).trans (by rw [← map_sub]; exact entry_norm f _)

theorem test_smooth : ContDiffAt ℝ 1 (test f) R := by
  have hd : ContDiffAt ℝ 1 (fun T => kernel (entry f T)) R :=
    (contDiffAt_const.sub (contDiffAt_const.mul (entry f).contDiff.contDiffAt)).inv (regular hR)
  exact Complex.reCLM.contDiff.contDiffAt.comp R hd

theorem test_deriv (U : Operator) : ‖fderiv ℝ (test f) R U‖ ≤ ‖f‖^2 * ‖U‖ := by
  have hd := ((kernel_deriv hR).hasFDerivAt.restrictScalars ℝ)
  have he := (Complex.reCLM.hasFDerivAt.comp R (hd.comp R (entry f).hasFDerivAt)).fderiv
  change ‖fderiv ℝ (Complex.reCLM ∘ kernel ∘ entry f) R U‖ ≤ _
  rw [he,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,Real.norm_eq_abs]
  refine (Complex.abs_re_le_norm _).trans ?_
  change ‖entry f U • (Complex.I / (1 - Complex.I * entry f R)^2)‖ ≤ _
  rw [norm_smul,← (kernel_deriv hR).deriv]
  exact (mul_le_of_le_one_right (norm_nonneg _) ((kernel_deriv_bound hR).trans
    (one_div_le_one_div_of_le (zero_lt_one) (one_le_pow₀ (le_add_of_nonneg_right hR)) |>.trans
      (by norm_num)))).trans (entry_norm f U)

end Critical.Shield.Method.Vary.Lens.Scalar
