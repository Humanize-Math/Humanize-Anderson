import Critical.TangentFlowSpaceNumbers
import Critical.TangentFlowSpaceDecay

noncomputable section
namespace Critical.Tangent.Cubic.Warm
open Filter Topology
set_option maxHeartbeats 650000

/-- Polynomial losses from the scale, the lower coupling bound and both
coordinates are paid for by a fraction of the exceptional probability. -/
theorem awake_allowance :
    ∀ᶠ A in atTop, 2 * Real.exp (-(1/100)*A) ≤ Real.exp (-(1/200)*A) ∧
      16*A^6*Real.exp (-(1/3200)*A) ≤ 1 := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (6:ℕ)
    (1/3200) (by norm_num)).const_mul 16
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (ge_mem_nhds zero_lt_one),
    eventually_ge_atTop (200:ℝ)] with A ha hu
  constructor
  · have hh : 2 ≤ Real.exp (1/200*A) := by
      linarith only [hu,Real.add_one_le_exp (1/200*A)]
    refine (mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le).trans_eq ?_
    rw [←Real.exp_add]
    ring_nf
  · simpa only [Real.rpow_natCast,neg_mul,mul_assoc] using ha

theorem awake_price {A N H g s c D F R : ℝ} (hn : 1 ≤ N) (ha : N ≤ A)
    (hg : 1 ≤ g*A) (hh : 0 ≤ H) (hs : 0 < s) (hc : 0 < c)
    (he : c*D ≤ 1/3200) (hf : 0 ≤ F) (hr : R ≤ D*A*Real.sqrt s)
    (hx : 16*A^6*Real.exp (-(1/3200)*A) ≤ 1) :
    2*(reach N*H/s^3/4)*Real.exp (-(1/1600)*A) ≤
      insertionRate N*g^2*H/s^3/8*loss N c F s R/4 := by
  have hp := zero_lt_one.trans_le hn
  have hA := hp.trans_le ha
  have hw : reach N ≤ A :=
    (Real.rpow_le_rpow_of_exponent_le hn (by norm_num : (1/40000000:ℝ) ≤ 1)).trans
      ((Real.rpow_one N).le.trans ha)
  have he₁ : Real.exp (-(1/3200)*A) ≤ loss N c F s R := by
    refine le_trans ?_ (le_add_of_nonneg_right (Real.exp_pos _).le)
    refine le_trans ?_ (le_mul_of_one_le_left (Real.exp_pos _).le (Real.one_le_rpow hn hf))
    refine Real.exp_le_exp.mpr ?_
    have h₁ := mul_le_mul_of_nonneg_left ((div_le_iff₀ (Real.sqrt_pos.mpr hs)).mpr hr) hc.le
    linarith only [h₁,mul_le_mul_of_nonneg_right he hA.le]
  have h₂ : 16*reach N * Real.exp (-(1/3200)*A) ≤ insertionRate N*g^2 := by
    rw [insertionRate,← div_eq_inv_mul,le_div_iff₀ (pow_pos hp _)]
    refine le_of_mul_le_mul_right ?_ (pow_pos hA 2)
    calc
      _ = 16*reach N*N^3*A^2*Real.exp (-(1/3200)*A) := by ring
      _ ≤ 16*A*A^3*A^2*Real.exp (-(1/3200)*A) := by
        have h₃ : 0 ≤ reach N := Real.rpow_nonneg hp.le _
        gcongr
      _ = 16*A^6*Real.exp (-(1/3200)*A) := by ring
      _ ≤ 1 := hx
      _ ≤ _ := by rw [←mul_pow]; exact one_le_pow₀ hg
  rw [show -(1/1600)*A = -(1/3200)*A + -(1/3200)*A by ring,Real.exp_add]
  have h₃ : 0 ≤ insertionRate N := inv_nonneg.mpr (pow_nonneg hp.le _)
  have h₄ := mul_le_mul h₂ he₁ (Real.exp_pos _).le (mul_nonneg h₃ (sq_nonneg _))
  calc
    _ = 16*reach N * Real.exp (-(1/3200)*A) * Real.exp (-(1/3200)*A) * (H/s^3/32) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right h₄ (by positivity : 0 ≤ H/s^3/32)).trans_eq (by ring)
end Critical.Tangent.Cubic.Warm
