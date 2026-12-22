import Critical.LinearLifts
import Critical.Dyadic

/-! Backward control of clock and matrix differences before the mass
has been aligned. This argument also allows a nonzero discrepancy
at the top of the last complete dyadic strip. -/
noncomputable section
namespace Critical.LinearFlow
open Filter Topology Secant Coordinates
set_option maxHeartbeats 260000
variable {K δ κ : ℝ}

private theorem reverse_triangle (y z : ℝ) (G H : Kinetic) {N : ℝ} (hn : 0 ≤ N) :
    weight N y G ≤ weight N z H + weight N (z-y) (H-G) := by
  have ha := abs_add_le z (y-z)
  rw [show z+(y-z)=y by ring,abs_sub_comm y z] at ha
  have hb := norm_add_le H (G-H)
  rw [show H+(G-H)=G by abel,norm_sub_rev G H] at hb
  unfold weight
  linarith only [ha,mul_le_mul_of_nonneg_left hb hn]

theorem Comparison.descend (hK : 1 ≤ K) (hδ : 0 < δ) (hk : 0 < κ) :
    ∀ᶠ j in atTop, ∀ {y z : ℝ} {G H : Kinetic}, Comparison y z G H K (scale j) δ κ →
      weight (scale (j+1)) z H ≤ Real.exp (-(3*κ)*scale (j+1)) →
      weight (scale j) y G ≤ Real.exp (-(3*κ)*scale j) := by
  have hp : Tendsto (fun j => 2 * (factor K * scale j ^ (-δ))) atTop (𝓝 0) := by
    simpa using (((tendsto_rpow_neg_atTop hδ).comp scale_tendsto).const_mul (factor K)).const_mul 2
  filter_upwards [Comparison.rectangle hK hδ hk,
    hp.eventually (ge_mem_nhds (show (0:ℝ) < 1/4 by norm_num)),
    (scale_exp_tendsto hk).eventually (ge_mem_nhds (show (0:ℝ) < 1/64 by norm_num))]
    with j hrect hsmall hexp
  intro y z G H h htop
  have hn := scale_pos j
  have h₁ := (hrect y z G H h).propagate hn.le
  have h₂ : 0 ≤ weight (scale j) y G + weight (scale j) z H := by unfold weight; positivity
  have h₃ : weight (scale j) z H ≤ Real.exp (-(4*κ)*scale j) := by
    refine le_trans ?_ (htop.trans (Real.exp_le_exp.mpr ?_))
    · exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (scale_mono (Nat.le_succ j)) (norm_nonneg _))
    rw [scale_succ]
    linarith only [mul_pos hk hn]
  have h₄ : Real.exp (-(4*κ)*scale j) ≤ (1/64)*Real.exp (-(3*κ)*scale j) := by
    rw [show -(4*κ)*scale j = -κ * scale j + -(3*κ)*scale j by ring,Real.exp_add]
    exact mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le
  linarith only [reverse_triangle y z G H hn.le,h₁,h₃,h₄,
    mul_le_mul_of_nonneg_right hsmall h₂,Real.exp_pos (-(3*κ)*scale j)]

theorem Comparison.backward (hK : 1 ≤ K) (hδ : 0 < δ) (hk : 0 < κ) :
    ∀ᶠ j in atTop, ∀ n k : ℕ, j ≤ n → n ≤ k → ∀ (y : ℕ → ℝ) (G : ℕ → Kinetic),
      weight (scale k) (y k) (G k) ≤ Real.exp (-(3*κ)*scale k) →
      (∀ l, n ≤ l → l < k → Comparison (y l) (y (l+1)) (G l) (G (l+1)) K (scale l) δ κ) →
      weight (scale n) (y n) (G n) ≤ Real.exp (-(3*κ)*scale n) := by
  obtain ⟨j₀,h₀⟩ := eventually_atTop.mp (Comparison.descend hK hδ hk)
  filter_upwards [eventually_ge_atTop j₀] with j hj
  intro n k hn hnk y G htop hs
  refine Nat.decreasingInduction
    (motive := fun l _ => n ≤ l →
      weight (scale l) (y l) (G l) ≤ Real.exp (-(3*κ)*scale l))
    ?_ (fun _ => htop) hnk le_rfl
  intro l hl ih hnl
  exact h₀ l ((hj.trans hn).trans hnl) (hs l hnl hl) (ih (Nat.le_succ_of_le hnl))

end Critical.LinearFlow
