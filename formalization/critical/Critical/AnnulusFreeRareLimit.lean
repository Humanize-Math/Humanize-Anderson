import Critical.AnnulusFreeExponential

namespace Critical.Tangent.FreeSum
open Filter

theorem rare_volume : ∀ᶠ N : ℝ in atTop, ∀ hN : 0 < (N^12)⁻¹, decayPrice hN ≤ N^49 := by
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (Real.exp 1*decayBase)] with N h h'
  intro hN
  refine (price_at_scale (one_le_pow₀ h) hN).trans ?_
  rw [←pow_mul]
  exact (mul_le_mul_of_nonneg_right h' (by positivity)).trans_eq (pow_succ' N 48).symm

end Critical.Tangent.FreeSum
