import FixedMass.PhysicalSmallThresholdWeakCutoff

/-! The number of comparable-radius intervals is logarithmic in the
cutoff clock once the relative starting radius is at least polynomial. -/

open Filter Function
open scoped Topology

noncomputable section
namespace FixedMass

theorem tendsto_marked_roughThreshold_times_block_count
    (L : ℕ → ℝ) (N : ℕ → ℕ) {strength C : ℝ} (hStrength : 0 ≤ strength) (k : ℕ)
    (hL : Tendsto L atTop atTop)
    (hN : ∀ᶠ n in atTop, (N n:ℝ) ≤ C*(1+Real.log (L n))) :
    Tendsto (fun n => (N n:ℝ)*roughThreshold strength (L n) k) atTop (𝓝 0) := by
  have h := ((tendsto_roughThreshold_atTop_zero strength (k+1)).comp hL).const_mul C
  simp only [mul_zero] at h
  have hζ (n : ℕ) (hn : 1 ≤ L n) : 0 ≤ roughThreshold strength (L n) k := by
    unfold roughThreshold
    exact mul_nonneg (mul_nonneg hStrength (Real.rpow_nonneg (zero_le_one.trans hn) _))
      (pow_nonneg (add_nonneg zero_le_one (Real.log_nonneg hn)) _)
  refine squeeze_zero' ((hL.eventually_ge_atTop 1).mono fun n hn =>
    mul_nonneg (Nat.cast_nonneg _) (hζ n hn)) ?_ h
  filter_upwards [hL.eventually_ge_atTop 1,hN] with n hn hnN
  have hBound := mul_le_mul_of_nonneg_right hnN (hζ n hn)
  dsimp only [Function.comp_def]
  exact hBound.trans_eq (by unfold roughThreshold; rw [pow_succ]; ring)

theorem eventually_marked_logarithmic_block_prefactor_le
    (L : ℕ → ℝ) (N : ℕ → ℕ) (A : ℕ → ℝ) {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (k : ℕ) (hL : Tendsto L atTop atTop)
    (hN : ∀ᶠ n in atTop, (N n:ℝ) ≤ C*(1+Real.log (L n)))
    (hA : ∀ᶠ n in atTop, A n ≤ D*(1+Real.log (L n))^k) :
    ∀ᶠ n in atTop, (1+(N n:ℝ))*A n ≤ ((1+C)*D)*(L n)^(k+1) := by
  filter_upwards [hL.eventually_ge_atTop 1,hN,hA] with n hn hNn hAn
  have hL₀ : 0 < L n := zero_lt_one.trans_le hn
  have hLog₀ := Real.log_nonneg hn
  have hLog := Real.log_le_sub_one_of_pos hL₀
  have hScale : 1+Real.log (L n) ≤ L n := by linarith only [hLog]
  have hCount : 1+(N n:ℝ) ≤ (1+C)*L n := by
    have h := mul_le_mul_of_nonneg_left hScale hC
    nlinarith only [hn,hNn,h]
  have hA' := hAn.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (add_nonneg zero_le_one hLog₀) hScale k) hD)
  have hCount₀ : 0 ≤ 1+(N n:ℝ) := by positivity
  have hA₀ : 0 ≤ D*(L n)^k := mul_nonneg hD (pow_nonneg hL₀.le _)
  calc
    _ ≤ ((1+C)*L n)*(D*(L n)^k) :=
      (mul_le_mul_of_nonneg_left hA' hCount₀).trans (mul_le_mul_of_nonneg_right hCount hA₀)
    _ = _ := by rw [pow_succ]; ring

end FixedMass
