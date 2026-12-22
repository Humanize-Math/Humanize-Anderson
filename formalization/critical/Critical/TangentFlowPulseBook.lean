import Critical.TangentFlowPulseSmall

/-! Scale comparisons for the ordinary and one-jump local heat observations. -/
noncomputable section
namespace Critical.Tangent.Cubic.Warm
open Filter Topology
set_option maxHeartbeats 450000

theorem zone_price (C : ℝ) :
    ∀ᶠ N : ℝ in atTop, 1 ≤ N ∧ 1 ≤ reach N ∧
    ∀ {M g s d : ℝ}, M ≤ 2*N → 0 < g → 1 ≤ g*Real.sqrt M → 0 < s → 7 ≤ d →
      C ≤ s^3*(reach N*g/s^3*N^d) ∧
      C ≤ s^3*((insertionRate N*g^2*g/s^3)/2*N^d) := by
  filter_upwards [eventually_ge_atTop (2:ℝ),eventually_ge_atTop (2*C),
    reach_large.eventually (eventually_ge_atTop (1:ℝ))] with N hn hc hr
  have hn' : 1 ≤ N := by linarith only [hn]
  have hp := zero_lt_one.trans_le hn'
  refine ⟨hn',hr,?_⟩
  intro M g s d hm hg h hs hd
  have hm' : Real.sqrt M ≤ N := Real.sqrt_le_iff.mpr ⟨hp.le,
    hm.trans (by nlinarith only [hn])⟩
  have hv := h.trans (mul_le_mul_of_nonneg_left hm' hg.le)
  have he : N^7 ≤ N^d := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hn' (by norm_num; exact hd)
  constructor
  · have h₀ : C ≤ N := by linarith only [hc,hp]
    refine le_trans h₀ ?_
    have h₁ : N^2 ≤ N^d := (pow_le_pow_right₀ hn' (show 2 ≤ 7 by decide)).trans he
    calc
      N = 1*1*N := by ring
      _ ≤ reach N*(g*N)*N := mul_le_mul_of_nonneg_right
        (mul_le_mul hr hv zero_le_one (by linarith only [hr])) hp.le
      _ = s^3*(reach N*g/s^3*N^2) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₁ (by positivity)) (by positivity)
  · calc
      C ≤ N/2 := by linarith only [hc]
      _ ≤ (g*N)^3*N/2 := div_le_div_of_nonneg_right
        (le_mul_of_one_le_left hp.le (one_le_pow₀ hv)) zero_le_two
      _ = s^3*((insertionRate N*g^2*g/s^3)/2*N^7) := by
        unfold insertionRate
        field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he
          (by unfold insertionRate; positivity)) (by positivity)

end Critical.Tangent.Cubic.Warm

