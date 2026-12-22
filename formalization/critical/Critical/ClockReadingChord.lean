import Critical.StripChord

/-! A one-piece comparison of already estimated readings.
This partition only certifies the scalar and entrywise difference
bounds. It does not represent an extra physical flow. -/
noncomputable section
namespace Critical.Trajectory.Chart.Partition
open Modes Lifts
set_option maxHeartbeats 260000
variable {N K δ c x y d : ℝ}

def span (N δ : ℝ) : MatrixData := fun _ => N^(-(2*δ))

theorem span_size (hn : 0 < N) : ‖span N δ‖ = N^(-(2*δ)) := by
  unfold span
  rw [pi_norm_const,Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos hn _)]

def comparison (hk : 1 ≤ K) (hn : 1 ≤ N) (hc : 0 < c) (δ : ℝ) :
    Partition K N δ c where
  n := 1
  θ _ := N
  length := by simp only [Finset.sum_range_one]; linarith only [hn]
  count := by
    rw [Nat.cast_one]
    exact one_le_mul_of_one_le_of_one_le hk (one_le_pow₀ hn)
  nonneg _ _ := zero_le_one.trans hn
  anchor j := if j = 0 then 0 else span N δ
  speed j hj := by
    obtain rfl : j = 0 := by omega
    apply Secant.chord
    have h := zero_lt_one.trans_le hn
    simp only [Nat.zero_ne_one.symm,if_false,if_true,sub_zero,span_size h,
      moveCost,mul_div_cancel₀ _ h.ne']
    exact le_mul_of_one_le_left (Real.rpow_nonneg h.le _) hk
  rate := hc

theorem comparison_track (hk : 1 ≤ K) (hn : 1 ≤ N) (hc : 0 < c) (_hd : 0 < d)
    (h : |x-y| ≤ K*N^(-δ)/d) :
    (comparison hk hn hc δ).Track x y d := by
  let z (j : ℕ) := if j = 0 then x else y
  have hh := zero_lt_one.trans_le hn
  have hk' := zero_lt_one.trans_le hk
  apply of_changes (z:=z) (w:=fun _ => x) (u:=fun _ => x) rfl (by simp [z,comparison])
  · intro j hj
    change j < 1 at hj
    obtain rfl : j = 0 := by omega
    change |x-x| ≤ N*(K*Real.exp (-c*N))
    rw [sub_self,abs_zero]
    positivity
  · intro j _
    rw [sub_self,abs_zero]
    unfold fieldCost
    positivity
  intro j hj
  change j < 1 at hj
  obtain rfl : j = 0 := by omega
  change |y-x| ≤ K*N^δ/d * ‖span N δ - 0‖
  rw [sub_zero,span_size hh,abs_sub_comm]
  refine h.trans_eq ?_
  rw [div_mul_eq_mul_div,mul_assoc,← Real.rpow_add hh,show δ+-(2*δ) = -δ by ring]

theorem comparison_readings (hk : 1 ≤ K) (hn : 1 ≤ N) (hc : 0 < c)
    {G H : KineticMatrix} (hg : matrixCube G (K/N)) (hh : matrixCube H (K/N))
    (h : |x-y| ≤ K*N^(-δ)) : (comparison hk hn hc δ).Readings G H x y := by
  refine ⟨comparison_track hk hn hc zero_lt_one (by rwa [div_one]),1,1,?_⟩
  intro l m _
  refine ⟨by rw [abs_sub_comm];exact hg l m,by rw [abs_sub_comm];exact hh l m,
    comparison_track hk hn hc (zero_lt_one.trans_le hn) ?_⟩
  rw [sub_self,abs_zero]
  have := zero_lt_one.trans_le hk
  have := zero_lt_one.trans_le hn
  positivity

end Critical.Trajectory.Chart.Partition
