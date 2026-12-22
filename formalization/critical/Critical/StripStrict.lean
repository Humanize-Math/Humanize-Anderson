import Critical.StripBalance

/-! No matrix or clock exit on a prefix satisfying the weak bounds.
Uniformity includes the first and last points of each interval. -/
noncomputable section
namespace Critical.Trajectory.Body
open Filter Set Chart FixedMass
open scoped FixedMass Topology
set_option maxHeartbeats 260000
variable {x : Body} {L M N D δ u y β J : ℝ}

theorem matrix_strict (hD : 0 < D) :
    ∀ᶠ N in atTop, ∀ M : ℝ, N ≤ M → M ≤ 2*N → 4*D/N < 1/Real.sqrt M := by
  filter_upwards [eventually_gt_atTop (32*D^2)] with N hN
  intro M hm hu
  have hn : 0 < N := lt_trans (by positivity) hN
  have hp := hn.trans_le hm
  rw [div_lt_div_iff₀ hn (Real.sqrt_pos.mpr hp),one_mul]
  apply (sq_lt_sq₀ (by positivity) hn.le).mp
  rw [mul_pow,Real.sq_sqrt hp.le]
  linarith only [mul_le_mul_of_nonneg_left hu (sq_nonneg D),
    mul_lt_mul_of_pos_right hN hn]

theorem Safe.clock_lower (h : Safe β J M x) (hb : β ≤ 1) (hm : 4 ≤ M) :
    2 ≤ Body.clock x := by
  have hh : |Body.clock x/M-1| ≤ 2*β/1000 := h.clock
  have hp : (1:ℝ)/2 ≤ Body.clock x/M := by linarith only [hb,(abs_le.mp hh).1]
  rw [le_div_iff₀ (by linarith only [hm])] at hp
  linarith only [hp,hm]

structure Strict (β M : ℝ) (x : Body) : Prop where
  small : ‖kinetic x‖ < 1/Real.sqrt M
  clock : |Body.clock x/M-1| < 2*β/1000

theorem balanced_strict (hD : 0 < D) (hδ : 0 < δ) (hβ : 0 < β) (hb : β ≤ 1) (A : ℝ) :
    ∀ᶠ N in atTop, ∀ {M J u : ℝ} {x : Body}, N ≤ M → M ≤ 2*N → |u| ≤ A →
      Balanced u D δ N M x → Safe β J M x → Strict β M x := by
  obtain ⟨T,ht⟩ := eventually_atTop.mp
    (Seed.relative_clock (show 0 < β/1000 by positivity) (clockCost D δ + A))
  filter_upwards [matrix_strict hD,eventually_ge_atTop T,eventually_ge_atTop (4:ℝ)]
    with N hn hT h
  intro M J u x hm hh hu hg hs
  refine ⟨hg.matrix.trans_lt (hn M hm hh),?_⟩
  have he := ht M (hT.trans hm) _ (hs.clock_lower hb (h.trans hm))
  have hr := Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [h] : 1 ≤ N)
    (neg_nonpos.mpr hδ.le)
  have hc := hg.tuned.trans (mul_le_of_le_one_right (clockCost_pos hD hδ).le hr)
  have hd := abs_sub_le (deviation M x) u 0
  rw [sub_zero,sub_zero] at hd
  exact (he (hd.trans (add_le_add hc hu))).trans_lt (by linarith only [hβ])

end Critical.Trajectory.Body
