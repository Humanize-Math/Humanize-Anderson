import Critical.TransitArcScalarImprove

noncomputable section
namespace Critical.Tangent.Cubic.Ordered
open Filter Topology Origin Feed
set_option maxHeartbeats 260000
variable {N f σ : ℝ} {i j n : ℕ}

def Tiny (f N : ℝ) := N^2 * Real.exp (-f*N/64) ≤ (1/Real.sqrt N)^6

theorem tiny (hf : 0 < f) : ∀ᶠ N in atTop, Tiny f N := by
  have he := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑(5:ℕ)) (f/64) (by positivity)
  filter_upwards [he.eventually (ge_mem_nhds zero_lt_one),
    eventually_gt_atTop (0:ℝ)] with N hN hn
  rw [Real.rpow_natCast] at hN
  unfold Tiny
  rw [div_pow,one_pow,show Real.sqrt N^6 = N^3 by
    rw [show (6:ℕ) = 2*3 by decide,pow_mul,Real.sq_sqrt hn.le],
    le_div_iff₀ (by positivity),show -f*N/64 = -(f/64)*N by ring]
  convert hN using 1
  ring

theorem Tiny.fees (h : Tiny f N) (hn : Wide N) (hs : 0 ≤ σ)
    (hc : ((Finset.Ico i j).card:ℝ) ≤ N^2/8) (hu : n ≤ 5) :
    let H := Origin.root N
    let g := 1/Real.sqrt N
    ∑ _l ∈ Finset.Ico i j, Real.exp (-f*N/64) ≤ H^3*g^(n+1) ∧
    ∑ _l ∈ Finset.Ico i j, Real.exp (-f*N/64)*σ ≤ H^3*(duoScale N σ*g^n) := by
  intro H g
  have hN := zero_lt_one.trans_le hn.1
  have hh : 1 ≤ H := by unfold H;linarith only [hn.2.1]
  have hg : 0 < g := by unfold g;positivity
  have hg' : g ≤ 1 := one_div_le_one_div_of_le zero_lt_one
    (Real.one_le_sqrt.mpr hn.1) |>.trans (by norm_num)
  have he : ((Finset.Ico i j).card:ℝ)*Real.exp (-f*N/64) ≤ g^6 :=
    (mul_le_mul_of_nonneg_right (hc.trans (by linarith only [sq_nonneg N] : N^2/8 ≤ N^2))
      (Real.exp_pos _).le).trans h
  simp only [Finset.sum_const,nsmul_eq_mul]
  constructor
  · exact he.trans ((pow_le_pow_of_le_one hg.le hg' (by omega : n+1 ≤ 6)).trans
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hh)))
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right
    (he.trans (pow_le_pow_of_le_one hg.le hg' (by omega : n ≤ 6))) hs).trans ?_
  rw [mul_comm (g^n),duoScale]
  exact (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hs (one_le_pow₀ hh))
    (pow_nonneg hg.le n)).trans (le_mul_of_one_le_left (by change 0 ≤ H^10*σ*g^n;positivity)
      (one_le_pow₀ hh))

end Critical.Tangent.Cubic.Ordered
