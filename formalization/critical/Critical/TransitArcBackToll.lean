import Critical.TransitArcSourceMesh
import Critical.AlarmMassGreen

noncomputable section
namespace Critical.Tangent.Cubic.Feed
open Shield.Alarm.Mass (radiusTime radius_deriv pos)
open Set Filter Topology
set_option maxHeartbeats 270000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {tick : ℕ → ℝ} {Y F : ℕ → ℝ → E} {i j l : ℕ} {r t y K A : ℝ}

theorem radius_increases : Monotone radiusTime :=
  fun _ _ h => pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr h) _

def fees (tick : ℕ → ℝ) (Y : ℕ → ℝ → E) (i j : ℕ) :=
  ∑ l ∈ Finset.Ico i j, radiusTime (tick (l+1)) *
    ‖Y (l+1) (tick (l+1)) - Y l (tick (l+1))‖

omit [NormedSpace ℝ E] in
theorem fee_bound (hm : Monotone tick) (hi : i ≤ l) (ht : t ≤ tick (l+1)) :
    radiusTime t * jumps tick Y l j ≤ fees tick Y i j := by
  rw [jumps,Finset.mul_sum,fees]
  refine le_trans (Finset.sum_le_sum (s:=Finset.Ico l j) (fun u hu => ?_))
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico hi le_rfl) ?_)
  · exact mul_le_mul_of_nonneg_right
      (radius_increases (ht.trans (hm (Nat.succ_le_succ (Finset.mem_Ico.mp hu).1)))) (norm_nonneg _)
  · exact fun _ _ _ => mul_nonneg (pos _).le (norm_nonneg _)

def reverseBound (K t : ℝ) := -K / (2*radiusTime t)

theorem reverse_deriv (K t : ℝ) : HasDerivAt (reverseBound K) (K/radiusTime t) t := by
  have ht := pos t
  convert ((hasDerivAt_const t (-K)).div ((radius_deriv t).const_mul 2) (by positivity)) using 1
  field_simp
  ring

end Critical.Tangent.Cubic.Feed
