import FixedMass.Parameters
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! The leading variance and response solve the scalar equations of §4. -/

noncomputable section

namespace FixedMass

/-- The coefficient \(8I_0=(2\pi^2)^{-1}\) in the covariance equation. -/
def rgCoefficient : ℝ := (2 * Real.pi ^ 2)⁻¹

def flowDenominator (strength t : ℝ) : ℝ :=
  1 - (strength ^ 2 / lambdaCritical ^ 2) * t

def responseFlow (strength t : ℝ) : ℝ :=
  flowDenominator strength t ^ (-1 / 4 : ℝ)

theorem rgCoefficient_eq : rgCoefficient = (lambdaCritical ^ 2)⁻¹ := by
  rw [rgCoefficient, lambdaCritical_sq]

theorem flowDenominator_pos {strength t : ℝ} (hstrength : 0 < strength)
    (hcrit : strength < lambdaCritical) (ht : t ≤ 1) :
    0 < flowDenominator strength t := by
  have hq : 0 ≤ strength ^ 2 / lambdaCritical ^ 2 := by positivity
  have h := mul_le_mul_of_nonneg_left ht hq
  simp only [mul_one] at h
  exact (discriminant_pos hstrength hcrit).trans_le (sub_le_sub_left h 1)

private theorem hasDerivAt_flowDenominator (strength t : ℝ) :
    HasDerivAt (flowDenominator strength) (-(strength ^ 2 / lambdaCritical ^ 2)) t := by
  simpa only [flowDenominator, mul_one, zero_sub, id_eq] using
    (hasDerivAt_const t (1 : ℝ)).sub
      ((hasDerivAt_id t).const_mul (strength ^ 2 / lambdaCritical ^ 2))

theorem varianceFlow_initial (strength : ℝ) : varianceFlow strength 0 = strength ^ 2 := by
  simp [varianceFlow]

theorem responseFlow_initial (strength : ℝ) : responseFlow strength 0 = 1 := by
  simp [responseFlow, flowDenominator]

/-- The leading covariance profile solves \(v'=d_0 v^2\). -/
theorem hasDerivAt_varianceFlow {strength t : ℝ} (hstrength : 0 < strength)
    (hcrit : strength < lambdaCritical) (ht : t ≤ 1) :
    HasDerivAt (varianceFlow strength) (rgCoefficient * varianceFlow strength t ^ 2) t := by
  have hden := flowDenominator_pos hstrength hcrit ht
  convert (hasDerivAt_const t (strength ^ 2)).div
    (hasDerivAt_flowDenominator strength t) hden.ne' using 1
  unfold varianceFlow flowDenominator
  rw [rgCoefficient_eq, div_pow]
  ring

/-- The response equation has coefficient \(2I_0=d_0/4\). -/
theorem hasDerivAt_responseFlow {strength t : ℝ} (hstrength : 0 < strength)
    (hcrit : strength < lambdaCritical) (ht : t ≤ 1) :
    HasDerivAt (responseFlow strength)
      ((rgCoefficient / 4) * varianceFlow strength t * responseFlow strength t) t := by
  have hden := flowDenominator_pos hstrength hcrit ht
  have hPower := Real.hasDerivAt_rpow_const
    (x := flowDenominator strength t) (p := (-1 / 4 : ℝ)) (Or.inl hden.ne')
  convert hPower.comp t (hasDerivAt_flowDenominator strength t) using 1
  rw [Real.rpow_sub_one hden.ne', rgCoefficient_eq]
  unfold varianceFlow responseFlow flowDenominator
  ring

/-- The mixed noise covariance uses the response factor \(\beta^{-1}\)
at the terminal scale. -/
theorem responseFlow_terminal {strength : ℝ} (hstrength : 0 < strength)
    (hcrit : strength < lambdaCritical) :
    responseFlow strength 1 = (beta strength)⁻¹ := by
  obtain ⟨hb, _, hb4⟩ := beta_properties hstrength hcrit
  rw [responseFlow, flowDenominator, mul_one, ← discriminant, ← hb4]
  calc
    _ = ((beta strength) ^ (↑(4 : ℕ) : ℝ)) ^ (-1 / 4 : ℝ) := by
      rw [Real.rpow_natCast]
    _ = _ := by
      rw [← Real.rpow_mul hb.le]
      norm_num [Real.rpow_neg_one]

end FixedMass
