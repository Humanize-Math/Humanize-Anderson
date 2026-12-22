import PaperAlignment.SecantAssembly

noncomputable section
namespace Critical.LinearFlow.GridLine
open MeasureTheory Set Filter Topology Secant Coordinates
open scoped NNReal Interval
set_option maxHeartbeats 540000

variable {N K W δ D ξ ε C κ : ℝ} {a m G : Kinetic} {v : Fast} {i k : ℕ}
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]


theorem replace_nodes (f : ℝ → Fast) {x z : Fast} {H : ℝ} (hk : 0 < k)
    (hx : ‖f 0 - x‖ ≤ H) (hz : ‖f 1 - z‖ ≤ H) :
    ∃ u : ℕ → Fast, u 0 = x ∧ u k = z ∧ ∀ i < k,
      ‖u (i+1)-f (segmentAt k i 1)‖ + ‖f (segmentAt k i 0)-u i‖ ≤ 2*H := by
  let u := fun j => if j = 0 then x else if j = k then z else f (node k j)
  have he (j) : ‖f (node k j)-u j‖ ≤ H := by
    by_cases h : j = 0
    · simpa only [u,h,if_true,left] using hx
    by_cases h' : j = k
    · simpa only [u,h',if_pos,if_neg hk.ne',last hk] using hz
    · simpa only [u,if_neg h,if_neg h',sub_self,norm_zero] using (norm_nonneg _).trans hx
  refine ⟨u,by simp [u],by simp [u,hk.ne'],?_⟩
  intro i hi
  rw [right,norm_sub_rev,two_mul]
  exact add_le_add (he _) (he _)

theorem hold_budget (hκ : 0 < κ) :
    ∀ᶠ N in atTop, 2*((count N:ℝ)*(2*Real.exp (-(2*κ)*N)))/N ≤ Real.exp (-κ*N) := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑(5:ℕ)) κ hκ).const_mul 4
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (ge_mem_nhds zero_lt_one),eventually_ge_atTop (2:ℝ)]
    with N he hn
  rw [Real.rpow_natCast] at he
  have hh := (size hn (le_refl (1:ℝ))).2
  rw [one_mul] at hh
  have hu : 4*((count N:ℝ)*Real.exp (-κ*N)) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le)
      (by norm_num : (0:ℝ) ≤ 4)).trans he
  refine le_trans (div_le_self (by positivity) (show (1:ℝ) ≤ N by linarith)) ?_
  rw [show -(2*κ)*N = -κ*N + -κ*N by ring,Real.exp_add]
  linarith only [mul_le_mul_of_nonneg_right hu (Real.exp_pos (-κ*N)).le]

end Critical.LinearFlow.GridLine
