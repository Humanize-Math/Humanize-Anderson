import Critical.FastThetaBill

noncomputable section
namespace Critical.LinearFlow.Meter.Trace
open Set MeasureTheory Filter Topology PAM4D FixedMass Shield.Alarm.Mass
open scoped FixedMass
local instance fastGrowthGridOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 470000
local notation "I" => Grid 4
variable {s t x y A B : ℝ} {a L : Coordinates.Kinetic}

open Compare
namespace Growth
variable {K q b v d e h R g y' z : ℝ}

variable {f t₀ E : ℕ → ℝ} {n i : ℕ}

theorem iterate (ht : Monotone t₀) (hg : 0 ≤ g) (hf : ∀ j, 0 ≤ f j)
    (hE : ∀ j < n, 0 ≤ E j)
    (hr : ∀ j < n, f (j+1) ≤ f j*(1+g*(t₀ (j+1)-t₀ j)) + E j) (hi : i ≤ n) :
    f i ≤ (f 0 + ∑ j ∈ Finset.range i, E j) * Real.exp (g*(t₀ i-t₀ 0)) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h₀ := ht (Nat.zero_le (i+1))
    have hu : 1+g*(t₀ (i+1)-t₀ i) ≤ Real.exp (g*(t₀ (i+1)-t₀ i)) := by
      rw [add_comm]
      exact Real.add_one_le_exp _
    have hv := (mul_le_mul_of_nonneg_left hu (hf i)).trans
      (mul_le_mul_of_nonneg_right (ih (Nat.le_of_succ_le hi)) (Real.exp_pos _).le)
    have hw := le_mul_of_one_le_right (hE i hi) (Real.one_le_exp_iff.mpr
      (mul_nonneg hg (sub_nonneg.mpr h₀)))
    refine (hr i hi).trans ((add_le_add hv hw).trans_eq ?_)
    rw [Finset.sum_range_succ,mul_assoc,← Real.exp_add,
      show g*(t₀ i-t₀ 0)+g*(t₀ (i+1)-t₀ i)=g*(t₀ (i+1)-t₀ 0) by ring,←add_mul,add_assoc]

theorem gronwall (ht : Monotone t₀) (hg : 0 ≤ g) (hf : ∀ j, 0 ≤ f j)
    (hE : ∀ j < n, 0 ≤ E j)
    (hr : ∀ j < n, f (j+1) ≤ f j*(1+g*(t₀ (j+1)-t₀ j)) + E j)
    (hd : g*(t₀ n-t₀ 0) ≤ A) (hs : f 0 + ∑ j ∈ Finset.range n, E j ≤ B)
    (hi : i ≤ n) : f i ≤ B*Real.exp A := by
  refine (iterate ht hg hf hE hr hi).trans (mul_le_mul ?_ ?_ (Real.exp_pos _).le ?_)
  · refine le_trans (add_le_add le_rfl ?_) hs
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hi)
      fun j hj _ => hE j (Finset.mem_range.mp hj)
  · exact Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left
      (sub_le_sub_right (ht hi) _) hg).trans hd)
  exact (add_nonneg (hf _) (Finset.sum_nonneg fun j hj =>
    hE j (Finset.mem_range.mp hj))).trans hs

theorem travel (hg : 0 ≤ g)
    (hr : ∀ j < n, f j ≤ E j + g*(t₀ (j+1)-t₀ j))
    (hd : t₀ n-t₀ 0 ≤ A) (hs : ∑ j ∈ Finset.range n, E j ≤ B) :
    ∑ j ∈ Finset.range n, f j ≤ B + g*A := by
  have hh := Finset.sum_le_sum (s := Finset.range n) fun j hj => hr j (Finset.mem_range.mp hj)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_range_sub] at hh
  exact hh.trans (add_le_add hs (mul_le_mul_of_nonneg_left hd hg))

end Growth
end Critical.LinearFlow.Meter.Trace
