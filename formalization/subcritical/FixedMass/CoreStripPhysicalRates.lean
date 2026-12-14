import FixedMass.CoreStripNormalizedVariance
import FixedMass.Algebra

/-! Polynomial scale arithmetic for the §5.1 core/strip MGF.
The box size (L^2q_*) and (q_*=L^{-20}) give the amplitude power
(L^{-32}). The strip variance has power (L^{-3}). -/

open Filter Function
open scoped Topology

noncomputable section
namespace FixedMass

theorem tendsto_coarse_logPower_mul_rpow (p : ℕ) {a : ℝ} (ha : 1/4 ≤ a) :
    Tendsto (fun L : ℝ ↦ (1+Real.log L)^p * L^(-a)) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ (tendsto_terminal_log_rate p)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with L hL
    have h₀ := zero_le_one.trans hL
    have hLog := Real.log_nonneg hL
    positivity
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with L hL
    rw [mul_comm ((1+Real.log L)^p),show (-1/4 : ℝ) = -(1/4) by ring]
    have h := Real.rpow_le_rpow_of_exponent_le hL (neg_le_neg ha)
    exact mul_le_mul_of_nonneg_right h (pow_nonneg (by linarith only [Real.log_nonneg hL]) _)

theorem tendsto_coarse_stripMoment_envelope (A : ℝ) (p : ℕ) :
    Tendsto (fun L : ℝ ↦ L * Real.sqrt L * (A * (1+Real.log L)^p * L^(-3 : ℝ))) atTop (𝓝 0) := by
  have h := (tendsto_coarse_logPower_mul_rpow p (show (1 : ℝ)/4 ≤ 3/2 by norm_num)).const_mul A
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  rw [Real.sqrt_eq_rpow]
  have h : L * L^(1/2 : ℝ) * L^(-3 : ℝ) = L ^ (-(3/2) : ℝ) := by
    nth_rw 1 [← Real.rpow_one L]
    rw [← Real.rpow_add hL,← Real.rpow_add hL]
    congr 1
    norm_num
  rw [← h]
  ring

theorem tendsto_coarse_error_envelope (A : ℝ) :
    Tendsto (fun L : ℝ ↦ L * Real.sqrt L * (A * L^(-20 : ℝ))^2) atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 77/2 by norm_num)).const_mul (A^2)
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  rw [Real.sqrt_eq_rpow,mul_pow,← Real.rpow_mul_natCast hL.le]
  have h : L * L^(1/2 : ℝ) * L^((-20 : ℝ)*2) = L ^ (-(77/2) : ℝ) := by
    nth_rw 1 [← Real.rpow_one L]
    rw [← Real.rpow_add hL,← Real.rpow_add hL]
    congr 1
    norm_num
  rw [← h]
  ring

theorem tendsto_coarse_tilt_amplitude_envelope (A : ℝ) (p : ℕ) :
    Tendsto (fun L : ℝ ↦ L^3 * (A * (1+Real.log L)^p * L^(-32 : ℝ))) atTop (𝓝 0) := by
  have h := (tendsto_coarse_logPower_mul_rpow p (show (1 : ℝ)/4 ≤ 29 by norm_num)).const_mul A
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  have h : L^3 * L^(-32 : ℝ) = L^(-29 : ℝ) := by
    rw [← Real.rpow_natCast L 3,← Real.rpow_add hL]
    congr 1
    norm_num
  rw [← h]
  ring

theorem eventually_normalized_log_mgf_of_coarse_covariance
    {I : Type*} {l : Filter I} (L z δ fullVar coreVar stripVar stripMoment errBound logMoment : I → ℝ)
    (covMass : I → ℂ) (diagonalMass error : I → ℝ)
    {θ v d colours A B ε : ℝ} (p : ℕ) (hε : 0 < ε) (hvd : 0 ≤ d*v)
    (hL : Tendsto L l atTop) (hz : ∀ᶠ n in l, z n ≠ 0) (hδ : Tendsto δ l (𝓝 0))
    (hCov : Tendsto (fun n ↦ (L n : ℂ)*covMass n) l (𝓝 (v : ℂ)))
    (hDiag : Tendsto diagonalMass l (𝓝 d)) (hErr : Tendsto (fun n ↦ L n * error n) l (𝓝 0))
    (hDiff : ∀ᶠ n in l, ‖(fullVar n : ℂ) - (diagonalMass n : ℂ)*covMass n‖ ≤ error n)
    (hCore₀ : ∀ᶠ n in l, 0 ≤ coreVar n)
    (hStrip : ∀ᶠ n in l, 0 ≤ stripVar n ∧ stripVar n ≤ stripMoment n ∧
      stripMoment n ≤ A * (1+Real.log (L n))^p * (L n)^(-3 : ℝ))
    (hLocal : ∀ᶠ n in l, 0 ≤ errBound n ∧ errBound n ≤ B * (L n)^(-20 : ℝ))
    (hStd : ∀ᶠ n in l, |Real.sqrt (fullVar n) - Real.sqrt (coreVar n)| ≤ Real.sqrt (stripVar n) + errBound n)
    (hFinite : ∀ᶠ n in l, logMoment n ≤ (θ * L n * z n)^2/2 * Real.exp (δ n) *
      ((1-2/Real.sqrt (L n))⁻¹*coreVar n + (colours*Real.sqrt (L n))*stripMoment n + Real.sqrt (L n)*errBound n^2)) :
    ∀ᶠ n in l, logMoment n / (L n*z n^2) ≤ θ^2/2*(v*d) + ε := by
  let h := Real.sqrt ∘ L
  have hL₁ := hL.eventually_ge_atTop (1 : ℝ)
  have hL₀ : ∀ᶠ n in l, 0 < L n := hL₁.mono fun _ hn ↦ zero_lt_one.trans_le hn
  have hh : Tendsto h l atTop := by
    change Tendsto (fun n ↦ Real.sqrt (L n)) l atTop
    simpa only [Function.comp_def,Real.sqrt_eq_rpow] using
      (tendsto_rpow_atTop (show 0 < (1/2 : ℝ) by norm_num)).comp hL
  have hF := tendsto_scaledVariance_of_anchoredDiagonal L fullVar diagonalMass error covMass
    (hL₀.mono fun _ h ↦ h.le) hCov hDiag hErr hDiff
  have hS : Tendsto (fun n ↦ L n * h n * stripMoment n) l (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ ((tendsto_coarse_stripMoment_envelope A p).comp hL)
    · filter_upwards [hL₀,hStrip] with n hn hs
      exact mul_nonneg (mul_nonneg hn.le (Real.sqrt_nonneg _)) (hs.1.trans hs.2.1)
    · filter_upwards [hL₀,hStrip] with n hn hs
      exact mul_le_mul_of_nonneg_left hs.2.2 (mul_nonneg hn.le (Real.sqrt_nonneg _))
  have hSb : Tendsto (fun n ↦ L n * stripVar n) l (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ hS
    · filter_upwards [hL₀,hStrip] with n hn hs
      exact mul_nonneg hn.le hs.1
    · filter_upwards [hL₁,hStrip] with n hn hs
      have hH : 1 ≤ h n := by simpa only [h,comp_apply,Real.sqrt_one] using Real.sqrt_le_sqrt hn
      have hS₀ := hs.1.trans hs.2.1
      exact (mul_le_mul_of_nonneg_left hs.2.1 (zero_le_one.trans hn)).trans
        (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hS₀ hH) (zero_le_one.trans hn))
  have hE : Tendsto (fun n ↦ L n * h n * errBound n ^ 2) l (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ ((tendsto_coarse_error_envelope B).comp hL)
    · filter_upwards [hL₀] with n hn
      exact mul_nonneg (mul_nonneg hn.le (Real.sqrt_nonneg _)) (sq_nonneg _)
    · filter_upwards [hL₀,hLocal] with n hn hE
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hE.1 hE.2 2) (mul_nonneg hn.le (Real.sqrt_nonneg _))
  have hEn : Tendsto (fun n ↦ Real.sqrt (L n) * errBound n) l (𝓝 0) := by
    have hES : Tendsto (fun n ↦ Real.sqrt (L n * h n * errBound n ^ 2)) l (𝓝 0) := by
      simpa only [Real.sqrt_zero] using Real.continuous_sqrt.continuousAt.tendsto.comp hE
    refine squeeze_zero' ?_ ?_ hES
    · filter_upwards [hLocal] with n hE
      exact mul_nonneg (Real.sqrt_nonneg _) hE.1
    · filter_upwards [hL₁,hLocal] with n hn hE
      have hH : 1 ≤ h n := by simpa only [h,comp_apply,Real.sqrt_one] using Real.sqrt_le_sqrt hn
      have h₀ : 0 ≤ L n := zero_le_one.trans hn
      calc
        _ = Real.sqrt (L n * errBound n ^ 2) := by rw [Real.sqrt_mul h₀,Real.sqrt_sq hE.1]
        _ ≤ _ := Real.sqrt_le_sqrt (by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (sq_nonneg _) hH) h₀)
  have hC := tendsto_scaledVariance_core_of_standardDeviation_error L fullVar coreVar stripVar errBound hvd
    (hL₀.mono fun _ h ↦ h.le) hCore₀ hF hSb hEn hStd
  have hBound := eventually_normalized_log_mgf_core_strip_le L z h δ coreVar stripMoment errBound logMoment
    hε hL₀ hz hh hδ hC hS hE hFinite
  simpa only [mul_comm d v] using hBound

end FixedMass
