import PaperAlignment.FiniteDilation

/-! Exact rescaling, including the additive logarithm in the finite part. -/
noncomputable section
namespace Critical.TwoLoop.Return.FinitePart
open Filter MeasureTheory Set Metric PAM4D FixedMass Modes
open scoped Topology ContDiff
set_option maxHeartbeats 650000
local notation "X" => Coordinates 4
local notation "P" => ℝ × X

variable (m : UnitTorusMollifier) {T t : ℝ} {Q : Entries}


variable {a : ℝ} (ha : 0 < a)

theorem scaled_bubble (ℓ : ℝ) (Q : Entries) :
    bubble (scaled m ha) ℓ Q = bubble m (ℓ/a) Q := by
  let G := Matrix.of Q
  let F : X → ℝ := fun p => ((spectrum (scaled m ha) p)^2 + spectrum (scaled m ha) p) *
    ((1-Real.exp (-(ℓ^2)*matrixForm G p))^2 / (matrixForm G p)^2)
  have he (p : X) : F (a⁻¹ • p) = a^4 *
      (((spectrum m p)^2 + spectrum m p) *
        ((1-Real.exp (-((ℓ/a)^2)*matrixForm G p))^2 / (matrixForm G p)^2)) := by
    dsimp only [F]
    rw [scaled_spectrum,smul_inv_smul₀ ha.ne',form_scale,
      show -(ℓ^2) * (a⁻¹^2 * matrixForm G p) = -((ℓ/a)^2) * matrixForm G p by
        rw [div_eq_mul_inv]; ring]
    simp only [div_eq_mul_inv, mul_pow, mul_inv, inv_pow, inv_inv]
    ring
  have hdim : Module.finrank ℝ X = 4 := by simp [Coordinates,Module.finrank_pi]
  have hi := Measure.integral_comp_inv_smul_of_nonneg volume F ha.le
  simp only [he,integral_const_mul,hdim,smul_eq_mul] at hi
  exact congrArg (fun y : ℝ => 2 / (2*Real.pi)^4 * y)
    (mul_left_cancel₀ (pow_ne_zero 4 ha.ne') hi.symm)

theorem scaled_B (hQ : Q ∈ interior) :
    B (scaled m ha) Q = B m Q - d Q * Real.log a := by
  refine tendsto_nhds_unique (B_limit (scaled m ha) hQ) ?_
  have ht : Tendsto (fun ℓ : ℝ => ℓ/a) atTop atTop :=
    tendsto_id.atTop_div_const ha
  refine (((B_limit m hQ).comp ht).sub_const (d Q * Real.log a)).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with ℓ hℓ
  simp only [Function.comp_apply,scaled_bubble,Real.log_div hℓ.ne' ha.ne']
  ring

theorem scaled_C (hQ : Q ∈ interior) :
    C (scaled m ha) Q = C m Q + Real.log a := by
  rw [C,scaled_B m ha hQ,C,sub_div,mul_div_cancel_left₀ _ (d_pos hQ).ne']
  ring

end Critical.TwoLoop.Return.FinitePart
