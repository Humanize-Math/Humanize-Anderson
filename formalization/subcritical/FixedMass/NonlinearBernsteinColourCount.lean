import FixedMass.PhysicalCoarseMeshRates

/-! Absorbing the logarithmic palette size at the v9 rough threshold. -/

open Filter Function
open scoped Topology

noncomputable section
namespace FixedMass

set_option maxHeartbeats 1300000 in
theorem eventually_nonlinear_logPalette_le_exp {strength K : ℝ} (hstrength : 0 < strength) (hK : 0 ≤ K) :
    ∀ᶠ L : ℝ in atTop, ∀ {z : ℝ} {k₀ : ℕ}, 1 ≤ k₀ →
      strength*L^(-1/2 : ℝ)*(1+Real.log L)^k₀ ≤ z →
      K*(1+Real.log L)^4 ≤ Real.exp (L*z^2) := by
  have hLim : Tendsto (fun L : ℝ ↦ 1+Real.log L) atTop atTop :=
    tendsto_atTop_add_const_left _ _ Real.tendsto_log_atTop
  let c := Real.sqrt (6*K/(strength^2)^3)
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  filter_upwards [eventually_ge_atTop (1:ℝ),hLim.eventually_ge_atTop c] with L hL hLog
  intro z k₀ hk₀ hz
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  let b := 1+Real.log L
  have hb : 1 ≤ b := le_add_of_nonneg_right (Real.log_nonneg hL)
  have hb₀ : 0 ≤ b := zero_le_one.trans hb
  have hSq : 6*K/(strength^2)^3 ≤ b^2 := by
    rw [← Real.sq_sqrt (show 0 ≤ 6*K/(strength^2)^3 by positivity)]
    exact pow_le_pow_left₀ hc hLog 2
  have hK' : K ≤ (strength^2)^3*b^2/6 := by
    have h := (div_le_iff₀ (by positivity : 0 < (strength^2)^3)).mp hSq
    exact (le_div_iff₀ (by norm_num : (0:ℝ) < 6)).2
      (by simpa only [mul_comm K 6,mul_comm ((strength^2)^3) (b^2)] using h)
  have hZ : strength^2*b^2 ≤ L*z^2 := by
    have h1 : b ≤ b^k₀ := by simpa only [pow_one] using pow_le_pow_right₀ hb hk₀
    have h2 := pow_le_pow_left₀
      (show 0 ≤ strength*L^(-1/2 : ℝ)*b by positivity) ((mul_le_mul_of_nonneg_left h1 (by positivity)).trans hz) 2
    have h3 := mul_le_mul_of_nonneg_left h2 hL₀.le
    refine (le_of_eq ?_).trans h3
    rw [mul_pow,mul_pow,← Real.rpow_mul_natCast hL₀.le]
    have hR : L*L^((-1/2 : ℝ)*(2 : ℕ)) = 1 := by
      nth_rw 1 [← Real.rpow_one L]
      rw [← Real.rpow_add hL₀,show (1 : ℝ)+(-1/2)*((2:ℕ):ℝ) = 0 by norm_num,Real.rpow_zero]
    calc
      _ = (L*L^((-1/2 : ℝ)*(2 : ℕ)))*(strength^2*b^2) := by rw [hR,one_mul]
      _ = _ := by ring
  calc
    _ ≤ ((strength^2)^3*b^2/6)*b^4 := mul_le_mul_of_nonneg_right hK' (by positivity)
    _ = (strength^2*b^2)^3/(Nat.factorial 3 : ℝ) := by norm_num [Nat.factorial]; ring
    _ ≤ Real.exp (strength^2*b^2) := Real.pow_div_factorial_le_exp _ (by positivity) _
    _ ≤ _ := Real.exp_le_exp.mpr hZ

end FixedMass
