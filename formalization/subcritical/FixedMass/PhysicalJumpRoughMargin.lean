import FixedMass.PhysicalCoarsePointClipRate

/-! The exponentially small discrepancy of the pre- and post-jump
kernels fits within the threshold margin. -/

open Filter MeasureTheory PAM4D Set

noncomputable section
namespace FixedMass

theorem eventually_physicalRough_margin_le_sub_exp
    {strength A γ : ℝ} (hStrength : 0 < strength) (hγ : 0 < γ) :
    ∀ᶠ L : ℝ in atTop, ∀ {k₀ : ℕ} {z : ℝ}, roughThreshold strength L k₀ ≤ z →
      7*z/8 ≤ z-A*Real.exp (-(γ*L)) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 γ hγ).const_mul A
  simp only [Real.rpow_one,mul_zero] at h
  filter_upwards [h.eventually_le_const (show 0<strength/8 by positivity),eventually_ge_atTop (1:ℝ)] with L hExp hL k₀ z hz
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hBase := strength_div_le_of_roughThreshold_le hStrength hL hz
  have hCut : A*Real.exp (-(γ*L)) ≤ (strength/8)/L := by
    refine (le_div_iff₀ hL₀).2 ?_
    have h' : A*Real.exp (-(γ*L))*L = A*(L*Real.exp (-γ*L)) := by rw [neg_mul]; ring
    exact h'.le.trans hExp
  have hCut' : A*Real.exp (-(γ*L)) ≤ z/8 :=
    hCut.trans ((show (strength/8)/L = (strength/L)/8 by ring).le.trans
      (div_le_div_of_nonneg_right hBase (by norm_num)))
  linarith only [hCut']

end FixedMass
