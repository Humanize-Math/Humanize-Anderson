import FixedMass.CovarianceRiccatiStability

/-! The exact Riccati comparison profile on the physical logarithmic
clock, obtained from the manuscript's unit-time variance flow. -/

open Function MeasureTheory Set
open scoped Interval

noncomputable section
namespace FixedMass

def covarianceClockReference (strength L s : ℝ) : ℝ :=
  varianceFlow strength (s/L)/L

theorem covarianceClockReference_zero (strength L : ℝ) :
    covarianceClockReference strength L 0 = strength^2/L := by
  rw [covarianceClockReference,zero_div,varianceFlow_initial]

theorem hasDerivAt_covarianceClockReference {strength L s : ℝ} (hStrength : 0 < strength)
    (hCrit : strength < lambdaCritical) (hL : 0 < L) (hs : s ≤ L) :
    HasDerivAt (covarianceClockReference strength L)
      (rgCoefficient*covarianceClockReference strength L s^2) s := by
  have h₀ : s/L ≤ 1 := (div_le_iff₀ hL).2 (by simpa only [one_mul] using hs)
  have h₁ := (hasDerivAt_varianceFlow hStrength hCrit h₀).comp s ((hasDerivAt_id s).div_const L)
  have h₂ := h₁.div_const L
  convert h₂ using 1
  dsimp only [covarianceClockReference,id_eq]
  ring

theorem covarianceClockReference_bounds {strength L s : ℝ} (hStrength : 0 < strength)
    (hCrit : strength < lambdaCritical) (hL : 0 < L) (hs : s ≤ L) :
    0 ≤ covarianceClockReference strength L s ∧
      covarianceClockReference strength L s ≤ (strength^2/L)/(discriminant strength) := by
  have h₀ : s/L ≤ 1 := (div_le_iff₀ hL).2 (by simpa only [one_mul] using hs)
  have hden := flowDenominator_pos hStrength hCrit h₀
  have hDis := discriminant_pos hStrength hCrit
  have hden' : discriminant strength ≤ flowDenominator strength (s/L) := by
    have h := mul_le_mul_of_nonneg_left h₀ (show 0 ≤ strength^2/lambdaCritical^2 by positivity)
    exact sub_le_sub_left (h.trans_eq (mul_one _)) 1
  unfold covarianceClockReference varianceFlow
  refine ⟨div_nonneg (div_nonneg (sq_nonneg _) hden.le) hL.le,?_⟩
  refine (div_le_div_of_nonneg_right (div_le_div_of_nonneg_left (sq_nonneg _) hDis hden') hL.le).trans_eq ?_
  ring

theorem covarianceClockReference_integral {strength L S : ℝ} (hStrength : 0 < strength)
    (hCrit : strength < lambdaCritical) (hL : 0 < L) (hS : 0 ≤ S) (hSL : S ≤ L) :
    let b (s : ℝ) : ℂ := covarianceClockReference strength L s
    IntervalIntegrable (fun s ↦ (rgCoefficient : ℂ)*(b s)^2) volume 0 S ∧
      ∀ s ∈ Icc 0 S, b s = b 0+(∫ u in (0 : ℝ)..s,(rgCoefficient : ℂ)*(b u)^2) := by
  intro b
  have hD (s : ℝ) (hs : s ≤ L) : HasDerivAt b ((rgCoefficient : ℂ)*(b s)^2) s := by
    have h := (hasDerivAt_covarianceClockReference hStrength hCrit hL hs).ofReal_comp
    simpa only [b,Complex.ofReal_mul,Complex.ofReal_pow] using h
  have hC : ContinuousOn b (Icc 0 S) := fun s hs ↦
    (hD s (hs.2.trans hSL)).continuousAt.continuousWithinAt
  have hI : IntervalIntegrable (fun s ↦ (rgCoefficient : ℂ)*(b s)^2) volume 0 S := by
    have h : ContinuousOn (fun s ↦ (rgCoefficient : ℂ)*(b s)^2) (uIcc 0 S) := by
      rw [uIcc_of_le hS]
      exact continuousOn_const.mul (hC.pow 2)
    exact h.intervalIntegrable
  refine ⟨hI,?_⟩
  intro s hs
  have hSet : uIcc (0 : ℝ) s ⊆ uIcc 0 S := by rw [uIcc_of_le hs.1,uIcc_of_le hS]; exact Icc_subset_Icc_right hs.2
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u hu ↦ hD u ((show u ∈ Icc 0 s by simpa only [uIcc_of_le hs.1] using hu).2.trans (hs.2.trans hSL)))
    (hI.mono_set hSet)
  rw [he]
  ring

end FixedMass
