import PAM4D.NoiseLinear
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Gaussian tails from the exact even Wick moments of white noise. -/

open Filter MeasureTheory Set
open scoped BigOperators ENNReal InnerProductSpace

noncomputable section

namespace PAM4D

private theorem gaussian_square_lintegral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : Measurable X) {S : ℝ} (hS : 0 < S)
    (hI : ∀ n : ℕ, Integrable (fun ω => |X ω| ^ (2 * n)) P)
    (hM : ∀ n : ℕ, (∫ ω, |X ω| ^ (2 * n) ∂P) ≤ (uvPairingCount n : ℝ) * S ^ (2 * n)) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (|X ω| ^ 2 / (4 * S ^ 2))) ∂P) ≤ 2 := by
  let a (n : ℕ) (ω : Ω) : ℝ := (|X ω| ^ 2 / (4 * S ^ 2)) ^ n / n.factorial
  let d (n : ℕ) : ℝ := (4 * S ^ 2) ^ n * n.factorial
  have hd (n : ℕ) : 0 < d n := by dsimp [d]; positivity
  have ha (n : ℕ) (ω : Ω) : 0 ≤ a n ω := by dsimp [a]; positivity
  have hm (n : ℕ) : Measurable (a n) := by
    dsimp [a]
    fun_prop
  have he (ω : Ω) : ENNReal.ofReal (Real.exp (|X ω| ^ 2 / (4 * S ^ 2))) =
      ∑' n : ℕ, ENNReal.ofReal (a n ω) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => ha n ω) (by
      simpa only [a] using NormedSpace.expSeries_div_summable (𝕂 := ℝ) (|X ω| ^ 2 / (4 * S ^ 2)))]
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have heq (n : ℕ) : a n = fun ω => |X ω| ^ (2 * n) / d n := by
    ext ω
    dsimp [a, d]
    rw [div_pow, ← pow_mul, div_div]
  have hi (n : ℕ) : Integrable (a n) P := by
    rw [heq]
    exact (hI n).div_const _
  have hMom (n : ℕ) : (∫ ω, a n ω ∂P) ≤ (1 / 2 : ℝ) ^ n := by
    rw [heq, integral_div]
    apply (div_le_iff₀ (hd n)).mpr
    refine (hM n).trans ?_
    have hCount : (uvPairingCount n : ℝ) ≤ (2 : ℝ) ^ n * n.factorial := by
      exact_mod_cast uvPairingCount_factorial n
    refine (mul_le_mul_of_nonneg_right hCount (pow_nonneg hS.le _)).trans_eq ?_
    dsimp [d]
    rw [pow_mul S 2, mul_pow]
    have hTwo : ((1 / 2 : ℝ) ^ n * 4 ^ n) = 2 ^ n := by rw [← mul_pow]; norm_num
    rw [show (1 / 2 : ℝ) ^ n * (4 ^ n * (S ^ 2) ^ n * n.factorial) =
      ((1 / 2 : ℝ) ^ n * 4 ^ n) * (S ^ 2) ^ n * n.factorial by ring, hTwo]
    ring
  simp_rw [he]
  rw [lintegral_tsum (f := fun n ω => ENNReal.ofReal (a n ω))
    (fun n => (ENNReal.measurable_ofReal.comp (hm n)).aemeasurable)]
  calc
    _ = ∑' n : ℕ, ENNReal.ofReal (∫ ω, a n ω ∂P) := by
      congr 1
      ext n
      rw [ofReal_integral_eq_lintegral_ofReal (hi n) (.of_forall (ha n))]
    _ ≤ ∑' n : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ n) :=
      ENNReal.tsum_le_tsum (fun n => ENNReal.ofReal_le_ofReal (hMom n))
    _ = _ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)), tsum_geometric_two]
      norm_num

private theorem gaussian_abs_tail_of_even_moments {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} (hX : Measurable X) {S u : ℝ} (hS : 0 < S) (hu : 0 ≤ u)
    (hI : ∀ n : ℕ, Integrable (fun ω => |X ω| ^ (2 * n)) P)
    (hM : ∀ n : ℕ, (∫ ω, |X ω| ^ (2 * n) ∂P) ≤ (uvPairingCount n : ℝ) * S ^ (2 * n)) :
    P {ω | u < |X ω|} ≤ ENNReal.ofReal (2 * Real.exp (-(u / (2 * S)) ^ 2)) := by
  let F (ω : Ω) := ENNReal.ofReal (Real.exp (|X ω| ^ 2 / (4 * S ^ 2)))
  let d := ENNReal.ofReal (Real.exp ((u / (2 * S)) ^ 2))
  have hF : Measurable F := by dsimp [F]; fun_prop
  have hd : d ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hd' : d ≠ ⊤ := ENNReal.ofReal_ne_top
  have hSub : {ω | u < |X ω|} ⊆ {ω | d ≤ F ω} := by
    intro ω hω
    apply ENNReal.ofReal_le_ofReal
    rw [Real.exp_le_exp, div_pow, show (2 * S) ^ 2 = 4 * S ^ 2 by ring]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hu hω.le 2)
      (show 0 ≤ 4 * S ^ 2 by positivity)
  calc
    _ ≤ (∫⁻ ω, F ω ∂P) / d := (measure_mono hSub).trans (meas_ge_le_lintegral_div hF.aemeasurable hd hd')
    _ ≤ 2 / d := ENNReal.div_le_div_right (gaussian_square_lintegral hX hS hI hM) d
    _ = _ := by
      rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_div_of_pos (Real.exp_pos _), Real.exp_neg, div_eq_mul_inv]

/-- Gaussian tail for an actual white-noise evaluation. The scale may
be any positive upper bound for the norm of the test. -/
theorem WhiteNoiseLaw.evaluate_abs_gaussian_tail {E Ω : Type*} [MeasurableSpace E]
    [MeasurableSpace Ω] {ρ : Measure E} {P : Measure Ω} (W : WhiteNoiseLaw ρ P)
    (f : Lp ℝ 2 ρ) {S u : ℝ} (hS : 0 < S) (hf : ‖f‖ ≤ S) (hu : 0 ≤ u) :
    P {ω | u < |W.evaluate f ω|} ≤ ENNReal.ofReal (2 * Real.exp (-(u / (2 * S)) ^ 2)) := by
  apply gaussian_abs_tail_of_even_moments (W.measurable_evaluate f) hS hu (W.integrable_even_abs f)
  intro n
  rw [W.integral_even_abs, real_inner_self_eq_norm_sq, ← pow_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hf _) (by positivity)

/-- Gaussian tail for the increment of two white-noise evaluations. -/
theorem WhiteNoiseLaw.increment_abs_gaussian_tail {E Ω : Type*} [MeasurableSpace E]
    [MeasurableSpace Ω] {ρ : Measure E} {P : Measure Ω} (W : WhiteNoiseLaw ρ P)
    (f g : Lp ℝ 2 ρ) {S u : ℝ} (hS : 0 < S) (hf : ‖f - g‖ ≤ S) (hu : 0 ≤ u) :
    P {ω | u < |W.evaluate f ω - W.evaluate g ω|} ≤ ENNReal.ofReal (2 * Real.exp (-(u / (2 * S)) ^ 2)) := by
  apply gaussian_abs_tail_of_even_moments ((W.measurable_evaluate f).sub (W.measurable_evaluate g)) hS hu
    (fun n => (W.increment_even_abs f g n).1)
  intro n
  rw [(W.increment_even_abs f g n).2]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hf _) (by positivity)

end PAM4D
