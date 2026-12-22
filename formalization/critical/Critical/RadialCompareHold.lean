import Critical.StripMean

/-! The two errors from returning to the physical measurement occur
only at the ends. An exponentially small unscaled variation per piece
and per reset is enough on the whole dyadic strip. -/
noncomputable section
namespace Critical.Trajectory.StripChain
open Filter Set Topology

set_option maxHeartbeats 260000

variable {K c R : ℝ}

theorem endpoint_lower {q N : ℝ} (hn : 0 < N)
    (h : |2*Real.pi^2/q-N| ≤ N/4) : 1/N ≤ q := by
  obtain ⟨hl,hu⟩ := abs_le.mp h
  have hp : 0 < q := by
    by_contra! hq
    have hh := div_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2*Real.pi^2 by positivity) hq
    linarith only [hh,hl,hn]
  have hh : 2*Real.pi^2/q ≤ 5*N/4 := by linarith only [hu]
  rw [div_le_iff₀ hp] at hh
  rw [div_le_iff₀ hn]
  linarith only [hh,show (1:ℝ) ≤ Real.pi^2 from
    one_le_pow₀ (by linarith only [Real.two_le_pi] : 1 ≤ Real.pi)]

theorem charge_eventually (hK : 0 < K) (hc : 0 < c) (hR : 0 < R) :
    ∀ᶠ N : ℝ in atTop, 0 < N ∧ ∀ {L₀ q : ℝ} {n : ℕ},
      (n:ℝ) ≤ K*N^5 → L₀ ≤ 2*N → |2*Real.pi^2/q-N| ≤ N/4 →
      K*Real.exp (-c*N)*(L₀-N) + n*(K*Real.exp (-c*N)) ≤ R/60*q := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑(6:ℕ)) c hc).const_mul (K+K^2)
  rw [mul_zero] at ht
  filter_upwards [eventually_ge_atTop (1:ℝ),
    ht.eventually (gt_mem_nhds (show 0 < R/60 by positivity))] with N hn he
  have hp := zero_lt_one.trans_le hn
  refine ⟨hp,?_⟩
  intro L₀ q n hnum hl hq
  have hh := (show L₀-N ≤ N by linarith only [hl]).trans
    (le_self_pow₀ hn (by decide : (5:ℕ) ≠ 0))
  have hk : 0 ≤ K*Real.exp (-c*N) := by positivity
  refine (add_le_add (mul_le_mul_of_nonneg_left hh hk)
    (mul_le_mul_of_nonneg_right hnum hk)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (endpoint_lower hp hq) (by positivity : 0 ≤ R/60))
  rw [← mul_div_assoc,mul_one,le_div_iff₀ hp]
  refine le_trans (le_of_eq ?_) (le_of_lt he)
  rw [Real.rpow_natCast]
  ring

theorem hold_eventually (hK : 0 < K) (hc : 0 < c) (hR : 0 < R) :
    ∀ᶠ N : ℝ in atTop, ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [CompleteSpace E] {L₀ q₀ q a₀ a₁ d u : ℝ}
      {p : StripChain E (-L₀) (-N)} {x : E} {z w : ℕ → ℝ},
      p.Travels x z w (K*Real.exp (-c*N)) →
      (∀ j < p.n, |z (j+1)-w j| ≤ K*Real.exp (-c*N)) →
      (p.n:ℝ) ≤ K*N^5 → L₀ ≤ 2*N →
      |2*Real.pi^2/q₀-L₀| ≤ N/4 → |2*Real.pi^2/q-N| ≤ N/4 →
      u = a₀/q₀ → d ∈ Ioc (0:ℝ) 1 →
      |a₀-d^2*z 0| ≤ R/60*q₀ → |a₁-d^2*z p.n| ≤ R/60*q →
      ∃ h : Cap.Hold R u a₁ q, h.a₁ = a₁ := by
  filter_upwards [charge_eventually hK hc hR] with N h
  intro E _ _ _ L₀ q₀ q a₀ a₁ d u p x z w ht hj hn hl h₀ h₁ hu hd ha hb
  refine ⟨⟨N,L₀,N,q₀,a₀,a₁,d,z 0,z p.n,ht.held hj,h.1,le_rfl,hl,h₀,h₁,
    hu,hd,ha,hb,h.2 hn hl h₁,?_⟩,rfl⟩
  have hp := h.1
  rw [sub_self,abs_zero]
  exact mul_nonneg (by positivity) ((by positivity : 0 ≤ 1/N).trans (endpoint_lower h.1 h₁))

end Critical.Trajectory.StripChain
