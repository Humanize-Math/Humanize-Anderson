import FixedMass.RareGeometricRateLimits

/-! At a retained radius the microscopic part of the remainder disappears.
The physical endpoint in the estimate remains unchanged along the selected
sequence. Geometric comparison converts its logarithm to the scale index. -/

open Filter Function Set
open scoped Topology

noncomputable section
namespace FixedMass

theorem rare_log_power_le_geometric_index {η P q : ℝ} (hη : 0 < η) (hη₁ : η ≤ 1)
    (hP : 0 < P) (hq : 0 < q) (j k : ℕ) (hLo : P*q^j ≤ η) :
    (1+|Real.log η|)^k ≤ (1+|Real.log P|+|Real.log q|)^k*((j:ℝ)+1)^k := by
  have hl := Real.strictMonoOn_log.monotoneOn (mul_pos hP (pow_pos hq j)) hη hLo
  rw [Real.log_mul hP.ne' (pow_ne_zero _ hq.ne'),Real.log_pow] at hl
  have hηLog := Real.log_nonpos hη.le hη₁
  have hPLog := neg_le_abs (Real.log P)
  have hqLog := neg_le_abs (Real.log q)
  have hj : 0 ≤ (j:ℝ) := Nat.cast_nonneg _
  have hqLog' := mul_le_mul_of_nonneg_left hqLog hj
  have h₀ : 0 ≤ (1+|Real.log P|+|Real.log q|)*(1+(j:ℝ)) := by positivity
  have h₁ : 1+|Real.log η| ≤ (1+|Real.log P|+|Real.log q|)*(1+(j:ℝ)) := by
    rw [abs_of_nonpos hηLog]
    nlinarith only [hl,hPLog,hqLog',abs_nonneg (Real.log q),hj,
      mul_nonneg (abs_nonneg (Real.log P)) hj]
  simpa only [mul_pow,add_comm 1 (j:ℝ)] using
    (pow_le_pow_left₀ (by positivity : 0 ≤ 1+|Real.log η|) h₁ k)

theorem rare_selected_weightedError_of_endpoint_limits
    {I : Type*} {l : Filter I} [NeBot l]
    {η P q C M X Y : ℝ} (hη : 0 < η) (hη₁ : η ≤ 1)
    (hP : 0 < P) (hq : 0 < q) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (j k : ℕ) (hLo : P*q^j ≤ η)
    (ρ x y e : I → ℝ)
    (hρ : Tendsto ρ l (𝓝 η)) (hx : Tendsto x l (𝓝 X)) (hy : Tendsto y l (𝓝 Y))
    (he : Tendsto e l (𝓝 0))
    (hLocal : ∀ᶠ n in l, ‖x n-y n‖ ≤ C*(ρ n)^2*(1+|Real.log (ρ n)|)^k*M+e n) :
    ‖X-Y‖ ≤ (C*(1+|Real.log P|+|Real.log q|)^k)*η^2*((j:ℝ)+1)^k*M := by
  have hLog := (Real.continuousAt_log hη.ne').tendsto.comp hρ
  have hProfile := ((((hρ.pow 2).const_mul C).mul ((hLog.abs.const_add 1).pow k)).mul_const M).add he
  rw [add_zero] at hProfile
  have hLocal' := le_of_tendsto_of_tendsto (hx.sub hy).norm hProfile hLocal
  refine hLocal'.trans ?_
  calc
    _ ≤ C*η^2*((1+|Real.log P|+|Real.log q|)^k*((j:ℝ)+1)^k)*M :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (rare_log_power_le_geometric_index hη hη₁ hP hq j k hLo) (by positivity)) hM
    _ = _ := by ring

end FixedMass
