import Critical.Dyadic

/-!
# Changing anchors in a dyadic clock comparison

The exponentially small terms allow the same threshold for the clock
and the kinetic entries, including the additional division by N.
-/

noncomputable section
namespace Critical.Trajectory.Chart
open Filter Topology

private theorem switching_exp {K c : ℝ} (hK : 1 ≤ K) (hc : 0 < c) :
    ∀ᶠ N : ℝ in atTop,
      K*N^5*(K*Real.exp (-c*N)) + 4*N*(K*Real.exp (-c*N)) ≤ 1/N/N := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑(7:ℕ)) c hc).const_mul (5*K^2)
  rw [mul_zero] at ht
  filter_upwards [eventually_ge_atTop (1:ℝ),ht.eventually (gt_mem_nhds zero_lt_one)]
    with N hn he
  have hp := zero_lt_one.trans_le hn
  have hk := zero_lt_one.trans_le hK
  have hn' : N ≤ K*N^5 := (le_self_pow₀ hn (by norm_num : (5:ℕ) ≠ 0)).trans
    (le_mul_of_one_le_left (by positivity) hK)
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hn' (by norm_num : (0:ℝ) ≤ 4))
    (show 0 ≤ K*Real.exp (-c*N) by positivity))).trans ?_
  rw [le_div_iff₀ hp,le_div_iff₀ hp]
  refine le_trans (le_of_eq ?_) (le_of_lt he)
  rw [Real.rpow_natCast]
  ring

/-- At most K N⁵ switches, an interval of length at most 4N, and the
product of the measurement Lipschitz bound and the speed of the anchor.
The choices d = 1 and d = N are covered by a single eventual estimate. -/
theorem switch_cost {K δ c : ℝ} (hK : 1 ≤ K) (hδ : 0 < δ) (hu : δ < 1/4) (hc : 0 < c) :
    ∀ᶠ N : ℝ in atTop, ∀ d : ℝ, 1 ≤ d → d ≤ N →
      K*N^5*(K*Real.exp (-c*N)) +
        4*N*(K*Real.exp (-c*N) + (K*N^δ/d)*(K*N^(-(2*δ))/N)) ≤
          (1+4*K^2)*N^(-δ)/d := by
  filter_upwards [switching_exp hK hc] with N he
  intro d hd hu'
  have hn := hd.trans hu'
  have hp := zero_lt_one.trans_le hn
  have hd' := zero_lt_one.trans_le hd
  have hsmall : 1/N ≤ N^(-(2*δ)) := by
    rw [one_div,← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hn (by linarith only [hu])
  have hrate := hsmall.trans (Real.rpow_le_rpow_of_exponent_le hn
    (show -(2*δ) ≤ -δ by linarith only [hδ]))
  have hcost := he.trans ((div_le_div_of_nonneg_right hrate hp.le).trans
    (div_le_div_of_nonneg_left (by positivity) hd' hu'))
  have hpow : N^δ * N^(-(2*δ)) = N^(-δ) := by
    rw [← Real.rpow_add hp,show δ + -(2*δ) = -δ by ring]
  have hmove : 4*N*((K*N^δ/d)*(K*N^(-(2*δ))/N)) = 4*K^2*N^(-δ)/d := by
    rw [← hpow]
    field_simp
    ring
  rw [mul_add (4*N),← add_assoc,hmove]
  exact (add_le_add hcost le_rfl).trans_eq (by ring)

end Critical.Trajectory.Chart

