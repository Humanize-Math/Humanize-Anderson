import Critical.TransitRecord

/-! Compact extension of the last dyadic record. The test only
changes records outside the clock and matrix ranges. -/
noncomputable section
namespace Critical.Record.Box
open FixedMass Modes Trajectory.Body
set_option maxHeartbeats 260000

variable {β D J : ℝ} {j : ℕ} {x : Trajectory.Body} {z : Box}

def InRange (β D : ℝ) (j : ℕ) (z : Box) : Prop :=
  matrixCube z.matrix (D/scale j) ∧ |clock j z / scale j - 1| ≤ 2*β/1000

open Classical in
def screened (β D : ℝ) (j : ℕ) (z : Box) : Box :=
  if InRange β D j z then z else normalized z.2.1

theorem screened_range (hb : 0 < β) (hd : 0 < D) (j : ℕ) (z : Box) :
    InRange β D j (screened β D j z) := by
  unfold screened
  split
  · assumption
  constructor
  · rw [normalized_matrix]
    intro a b
    rw [sub_self,abs_zero]
    exact (div_pos hd (scale_pos j)).le
  rw [normalized_clock,div_self (scale_pos j).ne',sub_self,abs_zero]
  positivity

theorem safe_range (h : Trajectory.Body.Safe β J (scale j) (state j z))
    (hk : ‖kinetic (state j z)‖ ≤ D/scale j) : InRange β D j z := by
  refine ⟨by rw [← state_matrix j z]; exact Trajectory.Body.cube _ hk,?_⟩
  have he := clock_eq (scale_pos j) _ h.toInside
  rw [state_record] at he
  change (z.cutoff j).y = _ at he
  rw [clock,he,← state_matrix j z]
  exact h.clock

theorem screened_pack (h : Trajectory.Body.Safe β J (scale j) x)
    (hk : ‖kinetic x‖ ≤ D/scale j) (z : Box) :
    screened β D j (pack j x z) = pack j x z := by
  rw [screened,if_pos]
  exact safe_range (J := J) (by rwa [pack_id h.toInside]) (by rwa [pack_id h.toInside])

end Critical.Record.Box
