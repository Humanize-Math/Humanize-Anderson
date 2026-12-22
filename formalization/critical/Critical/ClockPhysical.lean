import Critical.ChartEntries

/-!
# Uniform physical bounds for anchored two-loop endpoints

The matrix box gives deterministic bounds for the determinant factor.
The last, possibly incomplete, dyadic step uses the physical terminal
cutoff and its true variance.
-/

noncomputable section
namespace Critical
open Filter Topology
set_option maxHeartbeats 850000

namespace Record.Box
open Finset

/-- A coarse upper bound is sufficient to control the reciprocal coefficient. -/
theorem det_upper (z : Box) : z.matrix.det ≤ 400 := by
  have he (i j : Fin 4) : |z.matrix i j| ≤ 2 := by
    have hh := abs_le.mp (z.cube i j)
    rw [Matrix.one_apply] at hh
    split at hh <;> rw [abs_le] <;> constructor <;> linarith only [hh]
  have ht (σ : Equiv.Perm (Fin 4)) :
      |Equiv.Perm.sign σ • ∏ i, z.matrix (σ i) i| ≤ (2:ℝ)^4 := by
    have hp : |∏ i, z.matrix (σ i) i| ≤ (2:ℝ)^4 := by
      rw [Finset.abs_prod]
      refine (prod_le_prod (fun _ _ => abs_nonneg _) (fun i _ => he (σ i) i)).trans ?_
      rw [prod_const,card_univ,Fintype.card_fin]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;>
      simpa only [hs,Units.smul_def,Units.val_one,Units.val_neg,one_smul,neg_smul,abs_neg]
        using hp
  rw [Matrix.det_apply]
  refine (le_abs_self _).trans ((abs_sum_le_sum_abs _ _).trans
    ((sum_le_sum (fun σ _ => ht σ)).trans ?_))
  rw [sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]
  norm_num [Nat.factorial]

end Record.Box

namespace Trajectory.Chart

private theorem terminal_half {u : ℝ} :
    ∀ᶠ i in Cutoff.approach u, i.length/2 ≤ i.y := by
  have he := (Cutoff.tendsto_iff.mp
    (show Tendsto id (Cutoff.approach u) (Cutoff.approach u) from tendsto_id)).2
  have hL := Cutoff.length_tendsto (u := u)
  filter_upwards [hL.eventually (eventually_ge_atTop 1),
    hL.eventually (eventually_ge_atTop (2*(1-u))),
    he.eventually (lt_mem_nhds (show (-1:ℝ) < 0 by norm_num))] with i h₀ h₁ h₂
  change -1 < i.y - (i.length + 21/32 * Real.log i.length + u) at h₂
  linarith only [h₁,h₂,Real.log_nonneg h₀]

private theorem variance_bound {i : Cutoff} {N : ℝ} (hn : 0 < N) (hy : N/2 ≤ i.y) :
    i.variance ≤ 64/N := by
  rw [i.reciprocal,inv_pow,← div_eq_mul_inv] at hy
  change N/2 ≤ 2*Real.pi^2/i.variance at hy
  have ht := (le_div_iff₀ i.variance_pos).mp hy
  have hu := pow_le_pow_left₀ Real.pi_nonneg Real.pi_le_four 2
  rw [le_div_iff₀ hn]
  linarith only [ht,hu]

/-- At the last index the reference matrix is exactly the identity. -/
theorem coefficient_bounds (q : Chart) (i : Cutoff) (x : ℝ) (l : ℕ) :
    q.coefficientAt i x l ≤ 1 ∧ 1/q.coefficientAt i x l ≤ 640 := by
  have hd : 1/8 ≤ (q.matrixAt i x l).det ∧ (q.matrixAt i x l).det ≤ 400 := by
    by_cases h : l < i.last
    · rw [matrixAt,if_pos h]
      exact ⟨(q.record i x l).det_lower,(q.record i x l).det_upper⟩
    · rw [matrixAt,if_neg h,Matrix.det_one]
      norm_num
  have hl : 1/4 ≤ Real.sqrt (q.matrixAt i x l).det :=
    Real.le_sqrt_of_sq_le ((by norm_num : (1/4:ℝ)^2 ≤ 1/8).trans hd.1)
  have hu : Real.sqrt (q.matrixAt i x l).det ≤ 20 := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by norm_num,hd.2.trans (by norm_num)⟩
  have hp : 4 ≤ Real.pi^2 := by nlinarith only [Real.two_le_pi]
  have hp' : Real.pi^2 ≤ 16 := by
    exact (pow_le_pow_left₀ Real.pi_nonneg Real.pi_le_four 2).trans (by norm_num)
  have h₀ : 1 ≤ 2*Real.pi^2 * Real.sqrt (q.matrixAt i x l).det := by
    exact (by norm_num : (1:ℝ) ≤ 2*4*(1/4)).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left hp (by norm_num)) hl (by norm_num) (by positivity))
  rw [coefficientAt,one_div,inv_inv]
  refine ⟨?_,?_⟩
  · simpa only [one_div,inv_one] using one_div_le_one_div_of_le zero_lt_one h₀
  · exact (mul_le_mul (mul_le_mul_of_nonneg_left hp' (by norm_num : (0:ℝ) ≤ 2))
      hu (Real.sqrt_nonneg _) (by norm_num)).trans (by norm_num)

/-- A single numerical bound works simultaneously at both ends of every
adjacent comparison, uniformly in the physical mass. -/
theorem anchored_constants (q : Chart) {u : ℝ} :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ i in Cutoff.approach u, ∀ x : ℝ, ∀ j < i.last,
      ∀ l ∈ Set.Icc j (j+1), ∀ p : TwoLoop.Endpoint, q.Anchored i x l p →
        p.q ≤ K / scale j ∧ p.D ≤ K ∧ 1/p.D ≤ K := by
  refine ⟨640,by norm_num,?_⟩
  filter_upwards [terminal_half (u := u)] with i hi
  intro x j hj l hl p hp
  have hy : scale j/2 ≤ (q.cutoffAt i x l).y := by
    by_cases hh : l < i.last
    · rw [cutoffAt,if_pos hh]
      exact (div_le_div_of_nonneg_right (scale_mono hl.1) (by norm_num)).trans
        ((q.record i x l).corridor l).lower
    · rw [cutoffAt,if_neg hh]
      exact (div_le_div_of_nonneg_right
        ((scale_mono hj.le).trans (dyadic_of_lt hj).1) (by norm_num)).trans hi
  obtain ⟨hd,hd'⟩ := q.coefficient_bounds i x l
  rw [hp.variance,hp.coefficient,varianceAt]
  exact ⟨(variance_bound (scale_pos j) hy).trans
    (div_le_div_of_nonneg_right (by norm_num) (scale_pos j).le),hd.trans (by norm_num),hd'⟩

end Trajectory.Chart
end Critical

