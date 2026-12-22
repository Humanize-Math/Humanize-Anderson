import Critical.LinearBackwardFast

/-! The two launches have the same physical clock and kinetic matrix.
A common initial reading is enough to start the backward induction. -/
noncomputable section
namespace Critical.LinearFlow
open Filter Topology Secant Coordinates
set_option maxHeartbeats 230000

variable {K δ κ : ℝ}

theorem Line.initial (hK : 1 ≤ K) (hδ : 0 < δ) (hk : 0 < κ) :
    ∀ᶠ j in atTop, ∀ {a b v : Fast} {y : ℝ} {G : Kinetic},
      Line a b 0 y G K (scale j) δ κ →
      ‖a-v‖ ≤ Real.exp (-(4*κ)*scale j) → ‖b-v‖ ≤ Real.exp (-(4*κ)*scale j) →
        weight (scale j) y G ≤ Real.exp (-(3*κ)*scale j) := by
  have hp : Tendsto (fun j => 2 * (factor K * scale j ^ (-δ))) atTop (𝓝 0) := by
    simpa using (((tendsto_rpow_neg_atTop hδ).comp scale_tendsto).const_mul (factor K)).const_mul 2
  filter_upwards [Joined.estimate hK hδ hk,
    hp.eventually (ge_mem_nhds (show (0:ℝ) < 1/2 by norm_num)),
    (scale_exp_tendsto hk).eventually (ge_mem_nhds (show (0:ℝ) < 1/16 by norm_num))]
    with j hchain hs he
  intro a b v y G h ha hb
  have hn := scale_pos j
  have hc := (hchain a b 0 y G h.joined).bound
  have ht := norm_add_le (b-v) (v-a)
  rw [sub_add_sub_cancel,norm_sub_rev v a] at ht
  have hw : 0 ≤ weight (scale j) y G := by unfold weight; positivity
  have hd := norm_sub_le (b-a) (b-a-normalize (scale j) y G)
  rw [sub_sub_cancel] at hd
  have he' : Real.exp (-(4*κ)*scale j) ≤ (1/16)*Real.exp (-(3*κ)*scale j) := by
    rw [show -(4*κ)*scale j = -κ * scale j + -(3*κ)*scale j by ring,Real.exp_add]
    exact mul_le_mul_of_nonneg_right he (Real.exp_pos _).le
  linarith only [to_weight hn.le y G,hd,hc,ht,ha,hb,he',mul_le_mul_of_nonneg_right hs hw]

end Critical.LinearFlow
