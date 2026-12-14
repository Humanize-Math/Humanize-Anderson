import PAM4D.ParametrixResidualBounds
import PAM4D.NoiseH7Transfer

/-! The shared deterministic shift is the finite sum of the bare
coefficients at mass one. Its envelope follows from the per-degree bound. -/

open Filter Finset MeasureTheory Set
open scoped BigOperators Topology

noncomputable section

namespace PAM4D

/-- Sum of the bare even-degree coefficients, indexed by half-degree. -/
def physicalBareCounterterm (N : ℕ) (C : ℕ → ℝ) : ℝ :=
  ∑ q ∈ Finset.Icc 1 N, C q

/-- The summation of the uniform per-degree bare estimate in §8. -/
theorem physicalBareCounterterm_abs_le (N : ℕ) {C : ℕ → ℝ} {A ε h b : ℝ}
    (hA : 0 ≤ A) (hε : 0 < ε) (hh : 0 ≤ h) (hb : 0 ≤ b) (hb₁ : b ≤ 1 / 2)
    (hCoeff : ∀ q ∈ Finset.Icc 1 N, |C q| ≤ A * ε⁻¹ ^ 2 * h * b ^ (2 * q - 2)) :
    |physicalBareCounterterm N C| ≤ 2 * A * ε⁻¹ ^ 2 * h := by
  have hSum : (∑ q ∈ Finset.Icc 1 N, b ^ (2 * q - 2)) ≤ 2 := by
    have h' := finite_geometric_tail_le (Finset.Icc 1 N) (fun q => 2 * q - 2) 0 hb
      (by linarith : b < 1)
      (by
        intro q hq r hr he
        change 2 * q - 2 = 2 * r - 2 at he
        have hq₀ := (Finset.mem_Icc.mp hq).1
        have hr₀ := (Finset.mem_Icc.mp hr).1
        omega)
      (fun _ _ => Nat.zero_le _)
    exact h'.trans (by rw [pow_zero]; exact (div_le_iff₀ (by linarith : 0 < 1 - b)).mpr (by linarith))
  calc
    _ ≤ ∑ q ∈ Finset.Icc 1 N, |C q| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ q ∈ Finset.Icc 1 N, A * ε⁻¹ ^ 2 * h * b ^ (2 * q - 2) := Finset.sum_le_sum hCoeff
    _ = (A * ε⁻¹ ^ 2 * h) * ∑ q ∈ Finset.Icc 1 N, b ^ (2 * q - 2) := by rw [Finset.mul_sum]
    _ ≤ (A * ε⁻¹ ^ 2 * h) * 2 := mul_le_mul_of_nonneg_left hSum (by positivity)
    _ = _ := by ring

/-- The actual deterministic shift in the common potential, including
the mass-one term, satisfies the growing-box envelope of §9. -/
theorem physicalBareShift_abs_le_growingPeriod (N : ℕ) {C : ℕ → ℝ} {A ε h H b : ℝ}
    (hA : 0 ≤ A) (hε : 0 < ε) (hε₁ : ε ≤ 1) (hh : 0 ≤ h) (hH : h ≤ H)
    (hb : 0 ≤ b) (hb₁ : b ≤ 1 / 2)
    (hCoeff : ∀ q ∈ Finset.Icc 1 N, |C q| ≤ A * ε⁻¹ ^ 2 * h * b ^ (2 * q - 2)) :
    |-(1 + physicalBareCounterterm N C)| ≤ (1 + 2 * A * H) * bridgeGrowingPeriod ε := by
  have hL : 1 ≤ bridgeGrowingPeriod ε := one_le_pow₀ ((one_le_inv₀ hε).2 hε₁)
  rw [abs_neg]
  calc
    _ ≤ 1 + |physicalBareCounterterm N C| := by simpa using abs_add_le (1 : ℝ) (physicalBareCounterterm N C)
    _ ≤ 1 + 2 * A * ε⁻¹ ^ 2 * h := add_le_add_left (physicalBareCounterterm_abs_le N hA hε hh hb hb₁ hCoeff) _
    _ ≤ bridgeGrowingPeriod ε + 2 * A * ε⁻¹ ^ 2 * H :=
      add_le_add hL (mul_le_mul_of_nonneg_left hH (by positivity))
    _ = _ := by unfold bridgeGrowingPeriod; ring

/-- Insert the physical coupling (g_arepsilon=lambda/sqrt{|log
arepsilon|}) into the deterministic shift bound. -/
theorem physicalBareShift_growingPeriod_eventually (N : ℝ → ℕ) (C : ℝ → ℕ → ℝ)
    {A Λ b coupling : ℝ} (hA : 0 ≤ A) (hΛ : 0 ≤ Λ) (hcoup : |coupling| ≤ Λ)
    (hb : 0 ≤ b) (hb₁ : b ≤ 1 / 2)
    (hCoeff : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ q ∈ Finset.Icc 1 (N ε), |C ε q| ≤
        A * ε⁻¹ ^ 2 * (bridgeNoiseCutoffCoupling coupling ε) ^ 2 * b ^ (2 * q - 2)) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      |-(1 + physicalBareCounterterm (N ε) (C ε))| ≤ (1 + 2 * A * Λ ^ 2) * bridgeGrowingPeriod ε := by
  have hSmall : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < Real.exp (-1) :=
    nhdsWithin_le_nhds (Iio_mem_nhds (Real.exp_pos _))
  filter_upwards [self_mem_nhdsWithin, hSmall, hCoeff] with ε hε hsmall hcoeff
  have hε₀ : 0 < ε := hε
  have hε₁ : ε ≤ 1 := hsmall.le.trans (Real.exp_le_one_iff.mpr (by norm_num))
  have hlog : 1 ≤ -Real.log ε := by
    have h := Real.log_lt_log hε₀ hsmall
    rw [Real.log_exp] at h
    linarith
  have hsqrt : 1 ≤ Real.sqrt (-Real.log ε) := by simpa using Real.sqrt_le_sqrt hlog
  have hG : |bridgeNoiseCutoffCoupling coupling ε| ≤ Λ := by
    rw [bridgeNoiseCutoffCoupling, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    apply (div_le_iff₀ (by linarith)).mpr
    exact hcoup.trans (le_mul_of_one_le_right hΛ hsqrt)
  have hH : (bridgeNoiseCutoffCoupling coupling ε) ^ 2 ≤ Λ ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hG 2
  exact physicalBareShift_abs_le_growingPeriod (N ε) hA hε₀ hε₁ (sq_nonneg _) hH hb hb₁ hcoeff

end PAM4D
