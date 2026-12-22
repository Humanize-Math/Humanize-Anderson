import Critical.MeasuredRuns

/-! The auxiliary upper record is indexed by the last full dyadic scale.
Its matrix is the identity and its normalized clock equals one.
The actual initial length and coupling continue to enter through
Chart.lengthAt and Chart.clockAt. -/
noncomputable section
namespace Critical.Record.Box
open FixedMass Modes
set_option maxHeartbeats 260000

def normalized (r : Set.Icc (-1:ℝ) 1) : Box :=
  ⟨⟨0,by norm_num⟩,r,⟨Real.sqrt 2 * Real.pi,by
    have hl : 1 ≤ Real.sqrt 2 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]
      norm_num
    have hu : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
    exact ⟨by simpa only [one_mul] using mul_le_mul_of_nonneg_right hl Real.pi_pos.le,
      mul_le_mul_of_nonneg_right hu Real.pi_pos.le⟩⟩,fun _ => ⟨0,by norm_num⟩⟩

theorem normalized_matrix (r : Set.Icc (-1:ℝ) 1) :
    (normalized r).matrix = 1 := by
  ext i j
  simp only [matrix,Matrix.of_apply,normalized,add_zero]

theorem normalized_clock (r : Set.Icc (-1:ℝ) 1) (j : ℕ) :
    clock j (normalized r) = scale j := by
  rw [clock,normalized_matrix,Matrix.det_one,Real.sqrt_one,mul_one,Cutoff.y,length]
  change 2 * Real.pi ^ 2 * scale j / (Real.sqrt 2 * Real.pi) ^ 2 = scale j
  rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  exact mul_div_cancel_left₀ _ (by positivity)

end Critical.Record.Box
