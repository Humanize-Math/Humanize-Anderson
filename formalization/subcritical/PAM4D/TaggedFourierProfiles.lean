import PAM4D.HeatFourier
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.Complex.RealDeriv

open Filter MeasureTheory
open scoped BigOperators NNReal

noncomputable section

namespace PAM4D

private theorem complexPhase_sub_one_le (θ : ℝ) :
    ‖Complex.exp (-Complex.I * (θ : ℂ)) - 1‖ ≤ |θ| := by
  let g (t : ℝ) := Complex.exp ((t : ℂ) * -Complex.I)
  have hg (t : ℝ) : HasDerivAt g (Complex.exp ((t : ℂ) * -Complex.I) * -Complex.I) t := by
    have h := (((hasDerivAt_id (t : ℂ)).mul_const (-Complex.I)).cexp).comp_ofReal
    simpa only [id_eq, one_mul] using h
  have hLip : LipschitzWith 1 g := by
    apply lipschitzWith_of_nnnorm_deriv_le (fun t => (hg t).differentiableAt)
    intro t
    rw [(hg t).deriv, ← NNReal.coe_le_coe]
    simp [norm_mul, Complex.norm_exp, Complex.mul_re]
  have h := hLip.dist_le_mul θ 0
  simpa only [g, Complex.ofReal_zero, zero_mul, Complex.exp_zero, NNReal.coe_one, one_mul, dist_eq_norm,
    sub_zero, Real.norm_eq_abs, mul_comm (θ : ℂ) (-Complex.I)] using h

/-- Choose the short coordinate representatives of a point on the
    compact torus, preserving the distance from zero in the sup metric. -/
theorem exists_torusLift_norm_le (L : ℝ) [Fact (0 < L)] (x : PAMTorus L) :
    ∃ z : Coordinates 4, torusProjection4 L z = x ∧ ‖z‖ ≤ ‖x‖ := by
  let y := torusRepresentative4 L x
  let k : Grid 4 := fun j => round (L⁻¹ * y j)
  let z := y - gridPoint L k
  have hy : torusProjection4 L y = x := torusProjection4_representative L x
  refine ⟨z, ?_, ?_⟩
  · change torusProjection4 L (y - gridPoint L k) = x
    rw [torusProjection4_sub, hy, sub_eq_self]
    funext j
    change (↑(L * (k j : ℝ)) : AddCircle L) = 0
    apply (AddCircle.coe_eq_zero_iff L).2
    exact ⟨k j, by rw [zsmul_eq_mul, mul_comm]⟩
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
    intro j
    have h : ‖z j‖ = ‖x j‖ := by
      calc
        _ = ‖(↑(y j) : AddCircle L)‖ := by
          change |y j - L * (k j : ℝ)| = ‖(↑(y j) : AddCircle L)‖
          rw [AddCircle.norm_eq]
          dsimp [k]
          rw [mul_comm]
        _ = _ := congrArg norm (congrFun hy j)
    rw [h]
    exact norm_le_pi_norm x j

theorem compactTorusCharacter_sub_one_le (L : ℝ) [Fact (0 < L)] (k : Grid 4) (x : PAMTorus L) :
    ‖compactTorusCharacter L k x - 1‖ ≤ (∑ j, |periodicFrequency L k j|) * dist x 0 := by
  obtain ⟨z, rfl, hz⟩ := exists_torusLift_norm_le L x
  rw [compactTorusCharacter_projection, spatialCharacter, ← Complex.ofReal_sum, dist_zero_right]
  calc
    _ ≤ |∑ j, periodicFrequency L k j * z j| := complexPhase_sub_one_le _
    _ ≤ ∑ j, |periodicFrequency L k j * z j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |periodicFrequency L k j| * ‖torusProjection4 L z‖ := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm z j).trans hz) (abs_nonneg _)
    _ = _ := (Finset.sum_mul _ _ _).symm

/-- The zero-mass part of a relative profile is small under low-frequency
    testing, from its actual first spatial moment on the compact torus. -/
theorem compactTorusFourier_zeroMass_bound (L : ℝ) [Fact (0 < L)] (k : Grid 4)
    {f : PAMTorus L → ℂ} (hf : Integrable f) (hZero : (∫ x, f x) = 0)
    (hMoment : Integrable (fun x => dist x 0 * ‖f x‖)) :
    ‖∫ x, f x * compactTorusCharacter L k x‖ ≤
      (∑ j, |periodicFrequency L k j|) * ∫ x, dist x 0 * ‖f x‖ := by
  let c : ℝ := ∑ j, |periodicFrequency L k j|
  have hChar := compactTorusCharacter_measurable L k
  have hI : Integrable (fun x => f x * compactTorusCharacter L k x) := by
    refine hf.norm.mono' (hf.aestronglyMeasurable.mul hChar.aestronglyMeasurable) (.of_forall fun x => ?_)
    simp [norm_mul, compactTorusCharacter_norm]
  have hSub : Integrable (fun x => f x * (compactTorusCharacter L k x - 1)) := by
    simpa only [mul_sub, mul_one] using hI.sub hf
  have hEq : (∫ x, f x * (compactTorusCharacter L k x - 1)) =
      ∫ x, f x * compactTorusCharacter L k x := by
    simp only [mul_sub, mul_one, integral_sub hI hf, hZero, sub_zero]
  rw [← hEq]
  calc
    _ ≤ ∫ x, ‖f x * (compactTorusCharacter L k x - 1)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, c * (dist x 0 * ‖f x‖) := by
      apply integral_mono hSub.norm (hMoment.const_mul c)
      intro x
      change ‖f x * (compactTorusCharacter L k x - 1)‖ ≤ c * (dist x 0 * ‖f x‖)
      simpa only [norm_mul, c, mul_assoc, mul_comm, mul_left_comm] using
        mul_le_mul_of_nonneg_left (compactTorusCharacter_sub_one_le L k x) (norm_nonneg (f x))
    _ = _ := integral_const_mul _ _

end PAM4D
