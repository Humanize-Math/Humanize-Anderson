import Critical.NodeActivation

/-!
# Summing the activations at first contact

The weighted probability at a single level pays for two inverse radii.
The total cost, including the number of levels, is bounded by 1/N.
The same threshold works for every N above the inverse squared coupling.
-/
noncomputable section
namespace Critical.Trajectory.FirstContact
open Filter Topology
set_option maxHeartbeats 650000

def levelCost (K δ N : ℝ) :=
  K*N^K*Real.exp (-(δ/10)*N) + Real.exp (-N)

theorem levelCost_nonneg {K δ N : ℝ} (hk : 0 ≤ K) (hn : 0 ≤ N) :
    0 ≤ levelCost K δ N := by
  unfold levelCost
  positivity

theorem level_le {K δ N : ℝ} (a : Readout.ActiveRadius δ N)
    (hk : 0 < K) (hd : 0 < δ) (hn : 4 ≤ N) :
    K*N^K*(a.w^2)⁻¹*a.p + Real.exp (-N) ≤ levelCost K δ N := by
  have hn' : 0 < N := by linarith only [hn]
  rw [levelCost,mul_assoc (K*N^K)]
  exact add_le_add (mul_le_mul_of_nonneg_left (a.weighted hd hn) (by positivity)) le_rfl

private theorem large_budget (K : ℝ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ N : ℝ in atTop, 4 ≤ N ∧ N^2*Real.exp (-2*δ*N) ≤ 1 ∧
      N*(2*Real.exp (-N) + K*N*levelCost K δ N) ≤ 1 := by
  have hh := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 (2*δ) (by positivity)
  have h₁ := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 1 zero_lt_one).const_mul 2
  have h₂ := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 1 zero_lt_one).const_mul K
  have h₃ := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (K+2) (δ/10)
    (by positivity)).const_mul (K^2)
  have ht := (h₁.add h₂).add h₃
  simp only [mul_zero,add_zero] at ht
  filter_upwards [eventually_ge_atTop (4:ℝ),
    hh.eventually (gt_mem_nhds zero_lt_one),ht.eventually (gt_mem_nhds zero_lt_one)]
    with N hn he hm
  have hp : 0 < N := by linarith only [hn]
  refine ⟨hn,?_,?_⟩
  · simpa only [Real.rpow_two,neg_mul] using le_of_lt he
  · refine le_trans (le_of_eq ?_) (le_of_lt hm)
    rw [levelCost,Real.rpow_add hp,Real.rpow_one,Real.rpow_two]
    ring_nf

private theorem ratio {g : ℝ} (hg : 0 < g) (hu : g ≤ 1) :
    Real.exp (1/2)*((g^(5/4:ℝ)+g^5)/g) ≤ 2*Real.exp (1/2)*g^(1/4:ℝ) := by
  have h₅ : g^5 ≤ g^(5/4:ℝ) := by
    rw [← Real.rpow_natCast g 5]
    exact Real.rpow_le_rpow_of_exponent_ge hg hu (by norm_num)
  have he : g^(5/4:ℝ)/g = g^(1/4:ℝ) := by
    calc
      _ = g^(5/4:ℝ)/g^(1:ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_sub hg]; norm_num
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (add_le_add (le_refl (g^(5/4:ℝ))) h₅) hg.le) (Real.exp_pos (1/2)).le).trans_eq ?_
  rw [add_div,he]
  ring

theorem stays_budget {K δ : ℝ} (hk : 0 < K) (hd : 0 < δ) :
    ∀ᶠ g : ℝ in 𝓝[>] 0, ∀ N : ℝ, (g^2)⁻¹ ≤ N →
      4 ≤ N ∧ Real.exp (-2*δ*N) ≤ g^4 ∧
      2*Real.exp (-N) + K*N*levelCost K δ N ≤ g^(1/4:ℝ) ∧
      Real.exp (1/2)*((g^(5/4:ℝ)+g^5)/g) ≤ 2*Real.exp (1/2)*g^(1/4:ℝ) := by
  obtain ⟨M,hm⟩ := eventually_atTop.1 (large_budget K hd)
  have hi : Tendsto (fun g : ℝ => (g^2)⁻¹) (𝓝[>] 0) atTop := by
    simp_rw [← inv_pow]
    exact (tendsto_pow_atTop (by norm_num)).comp tendsto_inv_nhdsGT_zero
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds (show (0:ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds,
    hi.eventually (eventually_ge_atTop M)] with g hg hu hM
  change 0 < g at hg
  intro N hN
  obtain ⟨hn,he,hb⟩ := hm N (hM.trans hN)
  have hn' : 0 ≤ N := by linarith only [hn]
  refine ⟨hn,?_,?_,ratio hg hu.le⟩
  · have hh := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
      (inv_nonneg.mpr (sq_nonneg _)) hN 2) (Real.exp_pos _).le).trans he
    rw [inv_pow,← pow_mul,← div_eq_inv_mul,div_le_iff₀ (by positivity),one_mul] at hh
    exact hh
  · have hv : 0 ≤ 2*Real.exp (-N) + K*N*levelCost K δ N :=
      add_nonneg (by positivity) (mul_nonneg (by positivity) (levelCost_nonneg hk.le hn'))
    have hh := (mul_le_mul_of_nonneg_right hN hv).trans hb
    rw [← div_eq_inv_mul,div_le_iff₀ (sq_pos_of_pos hg),one_mul] at hh
    refine hh.trans ?_
    rw [← Real.rpow_natCast g 2]
    exact Real.rpow_le_rpow_of_exponent_ge hg hu.le (by norm_num)

end Critical.Trajectory.FirstContact
