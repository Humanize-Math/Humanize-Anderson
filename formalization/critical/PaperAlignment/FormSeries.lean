import PaperAlignment.FormScales

/-! Summing the simultaneous cell counts at geometric thresholds.
A window containing at most 81 exp(4m) cells costs a polynomial
of degree five in 1+m. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Rows
open FixedMass PAM4D MeasureTheory ProbabilityTheory Modes Seed Filter
open scoped ENNReal FixedMass Topology
open Classical
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000
variable {r C B K : ℝ} {m : ℕ}

theorem point_series (hx : 0 ≤ r) (hu : r ≤ C) (hc : C^2 ≤ K)
    (hk : 9*(Real.exp 1)^2 ≤ K) (m : ℕ) :
    r^2 ≤ 9*level m^2 +
      ∑ i ∈ Finset.range (m+1), (if 3*level i < r then K*level i^2 else 0) := by
  have hp : 0 ≤ K := (sq_nonneg _).trans hc
  have hs (i : ℕ) : 0 ≤ (if 3*level i < r then K*level i^2 else 0) := by
    split <;> positivity
  induction m with
  | zero =>
    by_cases h : 3*level 0 < r
    · simp only [Nat.zero_add,Finset.range_one,Finset.sum_singleton,if_pos h]
      simp only [level,Nat.cast_zero,neg_zero,Real.exp_zero,one_pow,mul_one]
      exact ((pow_le_pow_left₀ hx hu 2).trans hc).trans (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 9))
    exact (pow_le_pow_left₀ hx (le_of_not_gt h) 2).trans (by
      rw [mul_pow,show (3:ℝ)^2=9 by norm_num]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hs i))
  | succ m ih =>
    by_cases h : 3*level (m+1) < r
    · rw [Finset.sum_range_succ,if_pos h]
      have he : level m = Real.exp 1 * level (m+1) := by
        unfold level
        rw [← Real.exp_add,Nat.cast_add,Nat.cast_one]
        congr 1
        ring
      rw [he,mul_pow,← mul_assoc] at ih
      linarith only [ih,mul_le_mul_of_nonneg_right hk (sq_nonneg (level (m+1))),
        sq_nonneg (level (m+1))]
    exact (pow_le_pow_left₀ hx (le_of_not_gt h) 2).trans (by
      rw [mul_pow,show (3:ℝ)^2=9 by norm_num]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hs i))

theorem window_series {ι : Type} (s : Finset ι) (x : ι → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hu : ∀ i, x i ≤ C) (hc : C^2 ≤ K)
    (hk : 9*(Real.exp 1)^2 ≤ K) (hb : 0 ≤ B)
    (hs : (s.card:ℝ) ≤ 3^4*(Real.exp m)^4)
    (ht : ∀ k ∈ Finset.range (4*m+1), level k^2*((s.filter (fun i => 3*level k < x i)).card:ℝ) ≤
      B*(1+(k:ℝ))^4) :
    ∑ i ∈ s, x i^2 ≤ 9*3^4+K*B*(1+4*(m:ℝ))^5 := by
  have hp : 0 ≤ K := (sq_nonneg _).trans hc
  refine (Finset.sum_le_sum (s := s) (fun i _ =>
    point_series (hx i) (hu i) hc hk (4*m))).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Finset.sum_comm]
  apply add_le_add
  · refine (mul_le_mul_of_nonneg_right hs (by positivity)).trans ?_
    have he : (Real.exp (m:ℝ))^4 * level (4*m)^2 ≤ 1 := by
      unfold level
      rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_one_iff]
      push_cast
      linarith only [Nat.cast_nonneg (α := ℝ) m]
    linarith only [he]
  refine le_trans (b := ∑ _k ∈ Finset.range (4*m+1), K*B*(1+4*(m:ℝ))^4) ?_ ?_
  · refine Finset.sum_le_sum fun k hk' => ?_
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,
      show ∀ a : ℝ, a * (K * level k^2) = K*(level k^2*a) by intro a; ring]
    have h₀ : (k:ℝ) ≤ 4*m := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hk')
    refine (mul_le_mul_of_nonneg_left (ht k hk') hp).trans ?_
    rw [← mul_assoc]
    gcongr
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  push_cast
  exact le_of_eq (by ring)

end Critical.Shield.Alarm.OffBall.Source.Rows