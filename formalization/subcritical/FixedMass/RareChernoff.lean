import FixedMass.RareSelection
import Mathlib.Probability.Moments.Basic

/-! The two-sided exponential exclusion at the cost of the limiting
linear field, including tests whose limiting variance vanishes. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace FixedMass

private theorem exists_chernoff_parameter {P S a : ℝ} (hP : 0 ≤ P) (hS : 0 ≤ S)
    (ha : Real.sqrt (2 * P * S) < a) :
    ∃ θ > 0, P < θ * a - θ ^ 2 * S / 2 := by
  have ha₀ : 0 < a := (Real.sqrt_nonneg _).trans_lt ha
  rcases hS.eq_or_lt with he | hp
  · refine ⟨(P + 1) / a, by positivity, ?_⟩
    rw [← he, mul_zero, zero_div, sub_zero, div_mul_cancel₀ _ ha₀.ne']
    linarith
  · refine ⟨a / S, by positivity, ?_⟩
    have hSquare := (sq_lt_sq₀ (Real.sqrt_nonneg (2 * P * S)) ha₀.le).2 ha
    rw [Real.sq_sqrt (by positivity)] at hSquare
    have hEq : a / S * a - (a / S) ^ 2 * S / 2 = a ^ 2 / (2 * S) := by
      field_simp
      ring
    rw [hEq, lt_div_iff₀ (by positivity)]
    nlinarith only [hSquare]

/-- Quadratic log-mgf upper bounds give each diagonal exclusion a
strictly larger rate than the event from which samples are selected. -/
theorem eventually_twoSided_exponent_gt_cost
    {Ω : Type*} [MeasurableSpace Ω] (μ : ℕ → Measure Ω)
    [∀ n, IsProbabilityMeasure (μ n)]
    (L : ℕ → ℝ) (hL : Tendsto L atTop atTop) (X : ℕ → Ω → ℝ)
    {P S a : ℝ} (hP : 0 ≤ P) (hS : 0 ≤ S) (ha : Real.sqrt (2 * P * S) < a)
    (hInt : ∀ n θ, Integrable (fun ω ↦ Real.exp ((θ * L n) * X n ω)) (μ n))
    (hMgf : ∀ (θ η : ℝ), 0 < η → ∀ᶠ n in atTop,
      mgf (X n) (μ n) (θ * L n) ≤ Real.exp ((θ ^ 2 * S / 2 + η) * L n)) :
    ∃ b > P, ∀ᶠ n in atTop,
      μ n {ω | a ≤ |X n ω|} ≤ ENNReal.ofReal (Real.exp (-b * L n)) := by
  obtain ⟨θ, hθ, hθGood⟩ := exists_chernoff_parameter hP hS ha
  let c := θ * a - θ ^ 2 * S / 2
  let b := (P + c) / 2
  let η := (c - b) / 2
  have hPc : P < c := hθGood
  have hcb : b < c := by
    change (P + c) / 2 < c
    rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 2), mul_two]
    exact add_lt_add_right hPc c
  have hη : 0 < η := half_pos (sub_pos.mpr hcb)
  have hPb : P < b := by
    change P < (P + c) / 2
    rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 2), mul_two]
    exact add_lt_add_left hPc P
  refine ⟨b, hPb, ?_⟩
  have hBig := (tendsto_atTop.1 hL) (max 0 (Real.log 2 / η))
  filter_upwards [hMgf θ η hη, hMgf (-θ) η hη, hBig] with n hnPos hnNeg hnBig
  have hLn : 0 ≤ L n := (le_max_left _ _).trans hnBig
  have hThreshold : Real.log 2 ≤ η * L n := by
    have h := (div_le_iff₀ hη).mp ((le_max_right _ _).trans hnBig)
    linarith only [h]
  have hUpper : (μ n).real {ω | a ≤ X n ω} ≤ Real.exp (-(c - η) * L n) := by
    calc
      _ ≤ Real.exp (-(θ * L n) * a) * mgf (X n) (μ n) (θ * L n) :=
        measure_ge_le_exp_mul_mgf a (mul_nonneg hθ.le hLn) (hInt n θ)
      _ ≤ Real.exp (-(θ * L n) * a) * Real.exp ((θ ^ 2 * S / 2 + η) * L n) :=
        mul_le_mul_of_nonneg_left hnPos (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; dsimp [c]; ring
  have hLower : (μ n).real {ω | X n ω ≤ -a} ≤ Real.exp (-(c - η) * L n) := by
    calc
      _ ≤ Real.exp (-(-θ * L n) * -a) * mgf (X n) (μ n) (-θ * L n) :=
        measure_le_le_exp_mul_mgf (-a) (by nlinarith only [mul_nonneg hθ.le hLn]) (hInt n (-θ))
      _ ≤ Real.exp (-(-θ * L n) * -a) * Real.exp (((-θ) ^ 2 * S / 2 + η) * L n) :=
        mul_le_mul_of_nonneg_left hnNeg (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; dsimp [c]; ring
  rw [← ofReal_measureReal (μ := μ n) (s := {ω | a ≤ |X n ω|})]
  apply ENNReal.ofReal_le_ofReal
  rw [show {ω | a ≤ |X n ω|} = {ω | X n ω ≤ -a} ∪ {ω | a ≤ X n ω} by
    ext ω
    simp [le_abs, le_neg, or_comm]]
  calc
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ Real.exp (-(c - η) * L n) + Real.exp (-(c - η) * L n) := add_le_add hLower hUpper
    _ = Real.exp (Real.log 2 - (c - η) * L n) := by
      rw [← two_mul, sub_eq_add_neg (Real.log 2), ← neg_mul,
        Real.exp_add, Real.exp_log (by norm_num)]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have hη' : c - η = b + η := by dsimp [η]; ring
      rw [hη']
      nlinarith only [hThreshold]

end FixedMass
