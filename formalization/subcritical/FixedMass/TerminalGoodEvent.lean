import FixedMass.TerminalInverse
import FixedMass.ScaleBudget

/-! Quantitative consequences of the rough tail at the terminal
scale in v9, §9.3. -/

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

noncomputable section
namespace FixedMass

def finalRadius (L : ℝ) : ℝ := L ^ (-1 / 16 : ℝ)

def roughThreshold (strength L : ℝ) (k : ℕ) : ℝ :=
  strength * L ^ (-1 / 2 : ℝ) * (1 + Real.log L) ^ k

theorem finalRoughThreshold_normalization {strength L : ℝ} (hL : 0 < L) (k : ℕ) :
    L * roughThreshold strength L k ^ 2 = strength ^ 2 * (1 + Real.log L) ^ (2 * k) := by
  have h : (L ^ (-1 / 2 : ℝ)) ^ (2 : ℕ) = L⁻¹ := by
    rw [← Real.rpow_mul_natCast hL.le]
    norm_num [Real.rpow_neg_one]
  rw [roughThreshold, mul_pow, mul_pow, h, ← pow_mul, mul_comm k 2]
  field_simp [hL.ne']

theorem tendsto_finalRoughThreshold_times_inverse_radius_sq (strength : ℝ) (k : ℕ) :
    Tendsto (fun L ↦ (finalRadius L)⁻¹ ^ 2 * roughThreshold strength L k) atTop (𝓝 0) := by
  have h := tendsto_terminal_log_rate k
  have hPower := tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 8 by norm_num)
  have hProd := (tendsto_const_nhds (x := strength)).mul (h.mul hPower)
  simp only [mul_zero] at hProd
  apply hProd.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  rw [finalRadius, roughThreshold, ← Real.rpow_neg hL.le, ← Real.rpow_mul_natCast hL.le]
  have hPowerEq : L ^ (-1 / 4 : ℝ) * L ^ (-(1 / 8) : ℝ) =
      L ^ (-(-1 / 16) * (2 : ℕ) : ℝ) * L ^ (-1 / 2 : ℝ) := by
    rw [← Real.rpow_add hL, ← Real.rpow_add hL]
    congr 1
    norm_num
  calc
    _ = strength * (L ^ (-1 / 4 : ℝ) * L ^ (-(1 / 8) : ℝ)) * (1 + Real.log L) ^ k := by ring
    _ = _ := by rw [hPowerEq]; ring

theorem finalRoughTail_superpolynomial {c strength : ℝ} (hc : 0 < c) (hstrength : 0 < strength)
    {k : ℕ} (hk : 1 ≤ k) (N : ℝ) :
    Tendsto (fun L : ℝ ↦ L ^ N * (finalRadius L)⁻¹ ^ 4 *
      Real.exp (-(c * L * roughThreshold strength L k ^ 2))) atTop (𝓝 0) := by
  let a := c * strength ^ 2
  have ha : 0 < a := mul_pos hc (sq_pos_of_pos hstrength)
  let cutoff := max 0 ((N + 1 / 4 + 1) / a)
  have hLog := (Real.tendsto_log_atTop.eventually_ge_atTop cutoff)
  apply squeeze_zero' ((eventually_ge_atTop (0 : ℝ)).mono (fun L hL ↦ by positivity))
    ?_ (tendsto_inv_atTop_zero (𝕜 := ℝ))
  filter_upwards [eventually_gt_atTop (0 : ℝ), hLog] with L hL hLogL
  have hLog₀ : 0 ≤ Real.log L := (le_max_left _ _).trans hLogL
  have hBig : N + 1 / 4 + 1 ≤ a * Real.log L := by
    have h := (div_le_iff₀ ha).mp ((le_max_right _ _).trans hLogL)
    linarith only [h]
  have hPow : (Real.log L) ^ 2 ≤ (1 + Real.log L) ^ (2 * k) :=
    (pow_le_pow_left₀ hLog₀ (by linarith) 2).trans
      (pow_le_pow_right₀ (by linarith) (Nat.mul_le_mul_left 2 hk))
  rw [mul_assoc c L, finalRoughThreshold_normalization hL, finalRadius,
    ← Real.rpow_neg hL.le, ← Real.rpow_mul_natCast hL.le, ← Real.rpow_add hL]
  rw [Real.rpow_def_of_pos hL, ← Real.exp_add,
    show L⁻¹ = Real.exp (-(Real.log L)) by rw [Real.exp_neg, Real.exp_log hL]]
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_right hBig hLog₀
  have h' := mul_le_mul_of_nonneg_left hPow ha.le
  push_cast
  rw [show -(-1 / 16 : ℝ) * 4 = 1 / 4 by norm_num]
  change Real.log L * (N + 1 / 4) + -(c * (strength ^ 2 * (1 + Real.log L) ^ (2 * k))) ≤ -Real.log L
  rw [← mul_assoc c, show c * strength ^ 2 = a by rfl]
  nlinarith only [h, h']

end FixedMass
