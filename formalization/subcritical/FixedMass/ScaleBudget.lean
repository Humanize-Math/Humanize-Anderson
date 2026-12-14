import FixedMass.Parameters

/-! Conversion from the physical scale to the exponent budget of v9,
§§1.2 and 10.3. -/

open Filter Set
open scoped Topology

noncomputable section
namespace FixedMass

def scaleFraction (ε c r : ℝ) : ℝ :=
  min 1 (Real.log (r / (c * ε)) / logCutoff ε)

theorem logCutoff_pos {ε : ℝ} (hε : 0 < ε) (hε₁ : ε < 1) :
    0 < logCutoff ε :=
  Real.log_pos ((lt_div_iff₀ hε).2 (by simpa using hε₁))

theorem exp_neg_logCutoff {ε : ℝ} (hε : 0 < ε) :
    Real.exp (-logCutoff ε) = ε := by
  rw [logCutoff, Real.exp_neg, Real.exp_log (div_pos zero_lt_one hε), one_div, inv_inv]

theorem scaleFraction_mem {ε c r : ℝ} (hε : 0 < ε) (hε₁ : ε < 1)
    (hc : 0 < c) (hr : c * ε ≤ r) :
    scaleFraction ε c r ∈ Icc (0 : ℝ) 1 := by
  unfold scaleFraction
  refine ⟨le_min zero_le_one (div_nonneg ?_ (logCutoff_pos hε hε₁).le), min_le_left _ _⟩
  exact Real.log_nonneg ((le_div_iff₀ (mul_pos hc hε)).mpr (by simpa using hr))

/-- The scale-exponential comparison used in the Poisson estimate. -/
theorem radius_ge_scaleFraction {ε c r : ℝ} (hε : 0 < ε) (hε₁ : ε < 1)
    (hc : 0 < c) (hr : 0 < r) :
    c * Real.exp (-(1 - scaleFraction ε c r) * logCutoff ε) ≤ r := by
  let L := logCutoff ε
  let s := Real.log (r / (c * ε))
  have hL : 0 < L := logCutoff_pos hε hε₁
  have hMul : scaleFraction ε c r * L ≤ s := (le_div_iff₀ hL).mp (min_le_right _ _)
  have hExp : Real.exp s = r / (c * ε) := Real.exp_log (div_pos hr (mul_pos hc hε))
  calc
    c * Real.exp (-(1 - scaleFraction ε c r) * L)
        ≤ c * Real.exp (-L + s) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith only [hMul])) hc.le
    _ = r := by
      rw [Real.exp_add]
      change c * (Real.exp (-logCutoff ε) * Real.exp s) = r
      rw [exp_neg_logCutoff hε, hExp, ← mul_assoc, mul_div_cancel₀ _ (mul_pos hc hε).ne']

theorem scale_exponential_cost {ε c r : ℝ} (hε : 0 < ε) (hε₁ : ε < 1)
    (hc : 0 < c) (hr : 0 < r) {k : ℕ} {I γ : ℝ}
    (hBudget : (k : ℝ) * (1 - scaleFraction ε c r) + γ ≤ I) :
    r⁻¹ ^ k * Real.exp (-I * logCutoff ε) ≤
      c⁻¹ ^ k * Real.exp (-γ * logCutoff ε) := by
  let L := logCutoff ε
  let t := scaleFraction ε c r
  have hL : 0 < L := logCutoff_pos hε hε₁
  have hRadius := radius_ge_scaleFraction hε hε₁ hc hr
  have hInv : r⁻¹ ≤ (c * Real.exp (-(1 - t) * L))⁻¹ :=
    inv_anti₀ (mul_pos hc (Real.exp_pos _)) hRadius
  calc
    _ ≤ (c * Real.exp (-(1 - t) * L))⁻¹ ^ k * Real.exp (-I * L) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (inv_nonneg.mpr hr.le) hInv k)
        (Real.exp_pos _).le
    _ = c⁻¹ ^ k * Real.exp ((k : ℝ) * ((1 - t) * L) - I * L) := by
      rw [mul_inv_rev, ← Real.exp_neg, mul_pow, ← Real.exp_nat_mul]
      rw [mul_comm (Real.exp _) (c⁻¹ ^ k), mul_assoc, ← Real.exp_add]
      congr 2
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      have h := mul_le_mul_of_nonneg_right hBudget hL.le
      change ((k : ℝ) * (1 - t) + γ) * L ≤ I * L at h
      linarith only [h]

end FixedMass
