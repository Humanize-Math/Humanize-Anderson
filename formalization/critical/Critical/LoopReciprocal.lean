import Critical.LoopTriangle

/-! The second half of the triangular convolution contributes
1 − log 2 to the finite part of a normalized return density. -/
noncomputable section
namespace Critical.TwoLoop.Return
open Filter MeasureTheory Set
open scoped Topology
set_option maxHeartbeats 260000
variable {T U K D : ℝ} {f g : ℝ → ℝ}

theorem reciprocal (ht : 0 < T) (hu : T ≤ U) :
    IntervalIntegrable (fun t => t⁻¹) volume T U ∧
    IntervalIntegrable (fun t => 1/t^2) volume T U := by
  have hn : ∀ t ∈ uIcc T U, t ≠ 0 := by
    rw [uIcc_of_le hu]
    exact fun _ h => (ht.trans_le h.1).ne'
  constructor
  · exact (continuousOn_id.inv₀ hn).intervalIntegrable
  exact (continuousOn_const.div (continuousOn_id.pow 2)
    (fun t h => pow_ne_zero 2 (hn t h))).intervalIntegrable

theorem integral_square (ht : 0 < T) (hu : T ≤ U) :
    (∫ t in T..U, 1/t^2) = T⁻¹ - U⁻¹ := by
  rw [← neg_sub_neg]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => -t⁻¹) ?_
    (reciprocal ht hu).2
  rw [uIcc_of_le hu]
  intro t h
  convert (hasDerivAt_inv (ht.trans_le h.1).ne').neg using 1
  simp [one_div,inv_pow]

theorem tilt_integral (ht : 0 < T) :
    (∫ t in T..2*T, t⁻¹ * tilt T t) = 1 - Real.log 2 := by
  have hu : T ≤ 2*T := by linarith
  obtain ⟨hi,hj⟩ := reciprocal ht hu
  have he (t : ℝ) : t⁻¹ * tilt T t = 2*T*(1/t^2) - t⁻¹ := by
    unfold tilt
    rw [div_eq_mul_inv,div_eq_mul_inv,← inv_pow]
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_sub (hj.const_mul _) hi,integral_inv_of_pos ht (ht.trans_le hu),
    intervalIntegral.integral_const_mul,integral_square ht hu,mul_div_cancel_right₀ _ ht.ne']
  congr 1
  field_simp
  ring

end Critical.TwoLoop.Return
