import FixedMass.RareGeometricInitialLp
import FixedMass.RareHeatLInf

/-! The established small-time L² heat defect gives the initial
Lᵖ exponent required by the rare form-domain argument. -/

open Filter Function MeasureTheory PAM4D Set TopologicalSpace
open scoped BigOperators ENNReal InnerProductSpace Topology FixedMass

noncomputable section
namespace FixedMass

set_option maxHeartbeats 650000
set_option maxRecDepth 3000

theorem exists_memLp_between_two_four_of_rareHeat_defect
    (u : EuclideanRealL2) {C β : ℝ} (_hC : 0 ≤ C) (hβ : 0 < β)
    (hDefect : ∀ t : ℝ, 0 < t → t ≤ 1 → ‖rareEuclideanHeatAtTime t u-u‖ ≤ C*t^β) :
    ∃ p : ℝ≥0∞, 2 < p ∧ p < 4 ∧ MemLp (⇑u) p volume := by
  let δ := min β 1
  let t (n : ℕ) := (1/2 : ℝ)^n
  let w (n : ℕ) := rareEuclideanHeatAtTime (t n) u
  let B₀ := ‖u‖/(4*Real.pi)
  let θ := (1/2 : ℝ)^(2*β)
  have hδ : 0 < δ := lt_min hβ zero_lt_one
  have hδ₁ : δ ≤ 1 := min_le_right _ _
  have hδβ : δ ≤ β := min_le_left _ _
  have hθ : 0 ≤ θ := Real.rpow_nonneg (by norm_num) _
  have hT (n : ℕ) : 0 < t n := by dsimp [t]; positivity
  have hTle (n : ℕ) : t n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hB₀ : 0 ≤ B₀ := div_nonneg (norm_nonneg _) (by positivity)
  have hGeo : (2 : ℝ)^δ*θ < 1 := by
    dsimp only [θ]
    rw [one_div,Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2),← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith only [hδβ,hβ])
  have hApprox (n : ℕ) : ‖u-w n‖^2 ≤ C^2*θ^n := by
    have h := pow_le_pow_left₀ (norm_nonneg _) (hDefect (t n) (hT n) (hTle n)) 2
    rw [norm_sub_rev] at h
    refine h.trans_eq ?_
    rw [mul_pow,← Real.rpow_natCast ((t n)^β) 2,← Real.rpow_mul (hT n).le]
    change (C^2)*(((1/2 : ℝ)^n)^(β*((2 : ℕ) : ℝ))) = C^2*((1/2 : ℝ)^(2*β))^n
    rw [show β*((2 : ℕ) : ℝ) = 2*β by push_cast; ring,Real.rpow_pow_comm (by norm_num : (0 : ℝ) ≤ 1/2)]
  have hBound (n : ℕ) : ∀ᵐ x ∂(volume : Measure (Coordinates 4)), ‖w n x‖ ≤ (B₀+1)*(2 : ℝ)^n := by
    have hScale : ‖u‖/(4*Real.pi*t n) = B₀*(2 : ℝ)^n := by
      dsimp only [B₀,t]
      rw [one_div,inv_pow,div_mul_eq_mul_div,div_eq_mul_inv,mul_inv,inv_inv]
      ring
    exact (ae_rareEuclideanHeatAtTime_norm_le_inverse_time (hT n) u).mono fun x hx =>
      (hx.trans_eq hScale).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
        (pow_nonneg (by norm_num) _))
  have hP : MemLp (⇑u) (ENNReal.ofReal (2+δ)) volume := memLp_of_geometric_L2_approximation u w
    (by linarith only [hB₀] : 0 < B₀+1) (sq_nonneg C) (by norm_num) hθ hδ hGeo hApprox hBound
  refine ⟨ENNReal.ofReal (2+δ),?_,?_,hP⟩
  · have h := ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < 2+δ) |>.mpr
      (show (2 : ℝ) < 2+δ by linarith only [hδ])
    simpa only [ENNReal.ofReal_ofNat] using h
  · have h := ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 4) |>.mpr
      (show (2 : ℝ)+δ < 4 by linarith only [hδ₁])
    simpa only [ENNReal.ofReal_ofNat] using h

end FixedMass
