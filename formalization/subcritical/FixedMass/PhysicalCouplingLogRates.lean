import FixedMass.CoreStripPhysicalRates
import FixedMass.PhysicalTerminalRough

/-! Fixed powers of the logarithmic loss remain small on the physical
cutoff scale, and the two logarithms used for the initial estimates
are comparable. -/

open Filter Function Set
open scoped Topology

noncomputable section
namespace FixedMass

theorem coupling_eq_logCutoff_rpow {strength ε : ℝ} (hL : 0 ≤ logCutoff ε) :
    coupling strength ε = strength*(logCutoff ε)^(-1/2:ℝ) := by
  rw [coupling,Real.sqrt_eq_rpow,div_eq_mul_inv,show (-1/2:ℝ) = -(1/2) by ring,Real.rpow_neg hL]

theorem tendsto_logCutoff_power_mul_coupling (strength : ℝ) (p : ℕ) :
    Tendsto (fun ε ↦ (1+Real.log (logCutoff ε))^p*coupling strength ε) cutoffFilter (𝓝 0) := by
  have h := ((tendsto_coarse_logPower_mul_rpow p (show (1:ℝ)/4 ≤ 1/2 by norm_num)).comp
    tendsto_logCutoff_atTop).const_mul strength
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [tendsto_logCutoff_atTop.eventually_ge_atTop (1:ℝ)] with ε hL
  change strength*((1+Real.log (logCutoff ε))^p*(logCutoff ε)^(-(1/2):ℝ)) = _
  rw [coupling_eq_logCutoff_rpow (zero_le_one.trans hL),show (-1/2:ℝ) = -(1/2) by ring]
  ring

theorem eventually_logCutoff_power_sq_mul_coupling_le (strength : ℝ) (p : ℕ) (D : ℝ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ ε in cutoffFilter, (D*(1+Real.log (logCutoff ε))^p)^2*coupling strength ε ≤ a := by
  have h := (tendsto_logCutoff_power_mul_coupling strength (2*p)).const_mul (D^2)
  rw [mul_zero] at h
  refine (h.eventually_le_const ha).mono fun ε hε ↦ ?_
  change D^2*((1+Real.log (logCutoff ε))^(2*p)*coupling strength ε) ≤ a at hε
  rw [mul_comm 2 p,pow_mul] at hε
  simpa only [mul_pow,mul_assoc] using hε

theorem eventually_logCoupling_le_logCutoff {strength : ℝ} (hStrength : 0 < strength) (p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ ε in cutoffFilter,
      (1-Real.log (coupling strength ε))^p ≤ C*(1+Real.log (logCutoff ε))^p := by
  let A := 1+|Real.log strength|
  have hA : 1 ≤ A := le_add_of_nonneg_right (abs_nonneg _)
  refine ⟨A^p,pow_nonneg (zero_le_one.trans hA) _,?_⟩
  have hg := (coupling_tendsto_real_cutoff_zero strength).eventually_le_const (by norm_num : (0:ℝ) < 1)
  filter_upwards [tendsto_logCutoff_atTop.eventually_ge_atTop (1:ℝ),hg] with ε hL hg₁
  let L := logCutoff ε
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hg₀ : 0 < coupling strength ε := div_pos hStrength (Real.sqrt_pos.mpr hL₀)
  have hLog : Real.log (coupling strength ε) = Real.log strength-Real.log L/2 := by
    unfold coupling
    rw [Real.log_div hStrength.ne' (Real.sqrt_pos.mpr hL₀).ne',Real.sqrt_eq_rpow,Real.log_rpow hL₀]
    ring
  have hBase : 1-Real.log (coupling strength ε) ≤ A*(1+Real.log L) := by
    rw [hLog]
    have h₁ : 1-Real.log strength ≤ A := by dsimp only [A]; linarith only [neg_le_abs (Real.log strength)]
    have h₂ : (1/2:ℝ)*Real.log L ≤ A*Real.log L :=
      mul_le_mul_of_nonneg_right ((by norm_num : (1/2:ℝ) ≤ 1).trans hA) (Real.log_nonneg hL)
    change 1-(Real.log strength-Real.log L/2) ≤ A*(1+Real.log L)
    calc
      _ = (1-Real.log strength)+(1/2)*Real.log L := by ring
      _ ≤ A+A*Real.log L := add_le_add h₁ h₂
      _ = _ := by ring
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by linarith only [Real.log_nonpos hg₀.le hg₁]) hBase _

end FixedMass
