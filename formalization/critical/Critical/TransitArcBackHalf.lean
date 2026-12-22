import Critical.TransitArcBackPeak

noncomputable section
namespace Critical.Tangent.Cubic.Feed
open Shield.Alarm.Mass (radiusTime radius_deriv pos)
open Set Filter Topology
set_option maxHeartbeats 270000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {tick : ℕ → ℝ} {Y F : ℕ → ℝ → E} {i j l : ℕ} {r t y K A : ℝ}

def halfMesh (tick : ℕ → ℝ) (i : ℕ) := tick i/2
def foldAt (Y : ℕ → ℝ → E) (t : ℝ) (i : ℕ) (u : ℝ) := Real.exp t • Y i (2*u)

theorem half_mem {a b : ℝ} (h : t ∈ Icc a b) : t/2 ∈ Icc (a/2) (b/2) :=
  ⟨div_le_div_of_nonneg_right h.1 zero_le_two,div_le_div_of_nonneg_right h.2 zero_le_two⟩

theorem fold_price (Y : ℕ → ℝ → E) (t : ℝ) (i : ℕ) (u : ℝ) :
    radiusTime (u/2)*‖foldAt Y t i (u/2)‖ =
      Real.exp (t-u)*(radiusTime u*‖Y i u‖) := by
  rw [foldAt,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),norm_smul,Real.norm_of_nonneg
    (Real.exp_pos _).le,radiusTime,radiusTime,← Real.exp_nat_mul,← Real.exp_nat_mul]
  push_cast
  rw [← mul_assoc,← Real.exp_add,← mul_assoc,← Real.exp_add]
  ring_nf

theorem fold_fees (hm : Monotone tick) (hi : i ≤ l) (ht : t ≤ tick (l+1)) :
    fees (halfMesh tick) (foldAt Y t) l j ≤ fees tick Y i j := by
  unfold fees
  refine le_trans (Finset.sum_le_sum (s:=Finset.Ico l j) (fun u hu => ?_))
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico hi le_rfl) ?_)
  · let U (n : ℕ) (x : ℝ) := Y (n+1) x - Y n x
    have hu' := ht.trans (hm (Nat.succ_le_succ (Finset.mem_Ico.mp hu).1))
    rw [halfMesh,foldAt,foldAt,← smul_sub]
    refine le_trans (le_of_eq (fold_price U t u (tick (u+1)))) ?_
    exact mul_le_of_le_one_left (mul_nonneg (pos _).le (norm_nonneg _))
      (Real.exp_le_one_iff.mpr (sub_nonpos.mpr hu'))
  · exact fun _ _ _ => mul_nonneg (pos _).le (norm_nonneg _)

theorem fold_deriv (h : HasDerivAt (Y i) (F i (2*r)) (2*r)) :
    HasDerivAt (foldAt Y t i) ((2:ℝ) • foldAt F t i r) r := by
  have hh := (h.scomp r ((hasDerivAt_id' r).const_mul 2)).const_smul (Real.exp t)
  simpa only [mul_one,smul_comm (Real.exp t) (2:ℝ),foldAt,Function.comp_def] using hh

end Critical.Tangent.Cubic.Feed
