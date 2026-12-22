import Critical.Physical
import Critical.Shooting
import Mathlib.MeasureTheory.Integral.Prod

/-!
Section 12.4. Detect the weak Sobolev norm by independent random quadratic
probes. Completing a square gives a bounded-test version of the conditional
Paley--Zygmund estimate, without a moment assumption on the inverse.
-/

noncomputable section

open MeasureTheory Filter Topology PAM4D FixedMass
open scoped ENNReal FixedMass

namespace Critical

variable {W : Type*} [MeasurableSpace W]

/-- The real part of the damped resolvent, subtracted from one. -/
def quadraticDetector (y : ℝ) := y^2 / (1 + y^2)

theorem quadraticDetector_nonneg (y : ℝ) : 0 ≤ quadraticDetector y := by
  unfold quadraticDetector
  positivity

theorem quadraticDetector_bound (y : ℝ) : ‖quadraticDetector y‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (quadraticDetector_nonneg y), quadraticDetector,
    div_le_iff₀ (by positivity)]
  linarith

theorem quadraticDetector_measurable : Measurable quadraticDetector := by
  unfold quadraticDetector
  fun_prop

/-- Only conditional moments over the auxiliary probe space occur. -/
structure ProbeMoments (P : Measure W) (q : W → ℝ) (r C : ℝ) : Prop where
  second : Integrable (fun w => q w ^ 2) P
  fourth : Integrable (fun w => q w ^ 4) P
  dominates : r^2 ≤ ∫ w, q w ^ 2 ∂P
  hypercontractive : (∫ w, q w ^ 4 ∂P) ≤ C * (∫ w, q w ^ 2 ∂P)^2

private theorem completion (t y : ℝ) :
    2*t * y^2 ≤ t^2 * quadraticDetector y + y^2 + y^4 := by
  unfold quadraticDetector
  field_simp
  rw [le_div_iff₀ (by positivity)]
  linarith only [mul_nonneg (sq_nonneg y) (sq_nonneg (t - (1 + y^2)))]

/-- Conditional second/fourth moment comparison with the bounded detector.
The choice `t = 1 + C * E Y²` avoids a division by a possibly zero moment. -/
theorem ProbeMoments.bound {P : Measure W} [IsProbabilityMeasure P]
    {q : W → ℝ} {r C : ℝ} (h : ProbeMoments P q r C)
    (hq : Measurable q) (hr : 0 ≤ r) (hC : 1 ≤ C) :
    (r / (1+r))^2 ≤ C * ∫ w, quadraticDetector (q w) ∂P := by
  let A := ∫ w, q w^2 ∂P
  let B := ∫ w, quadraticDetector (q w) ∂P
  let t := 1 + C*A
  have ha : r^2 ≤ A := h.dominates
  have ha₀ : 0 ≤ A := (sq_nonneg _).trans ha
  have hb₀ : 0 ≤ B := integral_nonneg fun _ => quadraticDetector_nonneg _
  have hC₀ := zero_lt_one.trans_le hC
  have ht : 0 < t := by unfold t; positivity
  have hi : Integrable (fun w => quadraticDetector (q w)) P :=
    (integrable_const (1 : ℝ)).mono' (quadraticDetector_measurable.comp hq).aestronglyMeasurable
      (.of_forall fun _ => quadraticDetector_bound _)
  have he : (∫ w, 2*t * q w^2 ∂P) ≤ ∫ w, t^2 * quadraticDetector (q w) + q w^2 + q w^4 ∂P :=
    integral_mono (h.second.const_mul _) (((hi.const_mul _).add h.second).add h.fourth)
      (fun w => completion t (q w))
  have hi' : Integrable (fun w => t^2 * quadraticDetector (q w) + q w^2) P :=
    (hi.const_mul _).add h.second
  rw [integral_const_mul, integral_add hi' h.fourth, integral_add (hi.const_mul _) h.second,
    integral_const_mul] at he
  change 2*t * A ≤ t^2 * B + A + (∫ w, q w^4 ∂P) at he
  have h₄ : (∫ w, q w^4 ∂P) ≤ C * A^2 := h.hypercontractive
  have hAB : A ≤ t * B := by
    apply le_of_mul_le_mul_left _ ht
    dsimp only [t] at he ⊢
    linarith only [he,h₄]
  calc
    _ ≤ A / (1+A) := by
      rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith [mul_nonneg ha₀ hr]
    _ ≤ C * B := by
      rw [div_le_iff₀ (by positivity)]
      refine hAB.trans ?_
      dsimp only [t]
      linarith [mul_le_mul_of_nonneg_right hC hb₀]

private theorem sq_mean_le {U : Type*} [MeasurableSpace U] {μ : Measure U}
    [IsProbabilityMeasure μ] {f : U → ℝ} (h : Integrable f μ)
    (hs : Integrable (fun x => f x ^ 2) μ) :
    (∫ x, f x ∂μ)^2 ≤ ∫ x, f x ^ 2 ∂μ := by
  let a := ∫ x, f x ∂μ
  have hle : (∫ x, (2*a)*f x ∂μ) ≤ ∫ x, f x ^ 2 + a^2 ∂μ := by
    apply integral_mono (h.const_mul _) (hs.add (integrable_const _))
    intro x
    dsimp
    linarith [sq_nonneg (a - f x)]
  rw [integral_const_mul, integral_add hs (integrable_const _), integral_const,
    show μ.real Set.univ = 1 by simp, one_smul] at hle
  unfold a at hle
  linarith

/-- Expected bounded test at a fixed realization of the probe. -/
def probeTest (μ : Law) (q : Fourier → W → ℝ) (w : W) :=
  ∫ x, quadraticDetector (q x w) ∂(μ : Measure Fourier)

private theorem test_integrable (μ : Law) (P : Measure W) [IsProbabilityMeasure P]
    {q : Fourier → W → ℝ} (hq : Measurable (Function.uncurry q)) :
    Integrable (Function.uncurry (fun x w => quadraticDetector (q x w)))
      ((μ : Measure Fourier).prod P) :=
  (integrable_const (1 : ℝ)).mono' (quadraticDetector_measurable.comp hq).aestronglyMeasurable
    (.of_forall fun _ => quadraticDetector_bound _)

theorem score_sq_le_probes (μ : Law) (P : Measure W) [IsProbabilityMeasure P]
    (q : Fourier → W → ℝ) (hq : Measurable (Function.uncurry q))
    {C : ℝ} (hC : 1 ≤ C)
    (hm : ∀ᵐ x ∂(μ : Measure Fourier), ProbeMoments P (q x) ‖to94 x‖ C) :
    score μ ^ 2 ≤ C * ∫ w, probeTest μ q w ∂P := by
  have hi := test_integrable μ P hq
  have hsq : Integrable (fun x => detector x ^ 2) (μ : Measure Fourier) := by
    refine (integrable_const (1 : ℝ)).mono'
      (detector_cont.pow 2).aestronglyMeasurable (.of_forall fun x => ?_)
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (detector_bound x)
  unfold probeTest
  rw [← integral_integral_swap hi, ← integral_const_mul]
  refine (sq_mean_le (detector_integrable μ) hsq).trans
    (integral_mono_ae hsq (hi.integral_prod_left.const_mul C) ?_)
  filter_upwards [hm] with x hx
  exact hx.bound (hq.comp (measurable_const.prodMk measurable_id)) (norm_nonneg _) hC

theorem quadratic_escape (μ : ℕ → Law) (P : Measure W) [IsProbabilityMeasure P]
    (q : Fourier → W → ℝ) (hq : Measurable (Function.uncurry q))
    {C : ℝ} (hC : 1 ≤ C)
    (hm : ∀ n, ∀ᵐ x ∂(μ n : Measure Fourier), ProbeMoments P (q x) ‖to94 x‖ C)
    (ht : ∀ᵐ w ∂P, Tendsto (fun n => probeTest (μ n) q w) atTop (𝓝 0)) :
    Tendsto (fun n => score (μ n)) atTop (𝓝 0) := by
  have he : Tendsto (fun n => ∫ w, probeTest (μ n) q w ∂P) atTop (𝓝 (∫ _ : W, (0 : ℝ) ∂P)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
      (.of_forall fun n => (test_integrable (μ n) P hq).integral_prod_right.aestronglyMeasurable)
      (.of_forall fun n => .of_forall fun w => ?_) (integrable_const _) ht
    simpa [probeTest] using norm_integral_le_of_norm_le_const
      (μ := (μ n : Measure Fourier)) (f := fun x => quadraticDetector (q x w))
      (.of_forall fun _ => quadraticDetector_bound _)
  rw [integral_zero] at he
  have hlim := he.const_mul C
  rw [mul_zero] at hlim
  have hlim' := hlim.sqrt
  rw [Real.sqrt_zero] at hlim'
  refine squeeze_zero (fun n => integral_nonneg detector_nonneg) (fun n => ?_) hlim'
  exact Real.le_sqrt_of_sq_le (score_sq_le_probes (μ n) P q hq hC (hm n))

section Smoothing

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- The two squared smoothing multipliers in the independent Gaussian probe. -/
def smoothDenominator (k : Mode) : ℝ :=
  (1 + frequency k.1) ^ 44 * (1 + frequency k.2) ^ 44

/-- The original Fourier coefficients are recovered by the factor
`energy k ^ 16` in the squared norm. -/
def smoothEntry (x : Fourier) (k : Mode) : ℝ :=
  energy k ^ 16 / smoothDenominator k * ‖x k‖ ^ 2

def smoothHSsq (x : Fourier) : ℝ := ∑' k : Mode, smoothEntry x k

theorem smoothDenominator_bounds (k : Mode) :
    energy k ^ 16 ≤ smoothDenominator k ∧ smoothDenominator k ≤ energy k ^ 94 := by
  have ha : 0 ≤ frequency k.1 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hb : 0 ≤ frequency k.2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have he := energy_ge k
  unfold smoothDenominator
  constructor
  · rw [← mul_pow]
    refine (pow_le_pow_right₀ he (show 16 ≤ 44 by decide)).trans ?_
    apply pow_le_pow_left₀ (by linarith)
    unfold energy
    linarith [mul_nonneg ha hb]
  · have h₁ : 1 + frequency k.1 ≤ energy k := by unfold energy; linarith
    have h₂ : 1 + frequency k.2 ≤ energy k := by unfold energy; linarith
    refine (mul_le_mul (pow_le_pow_left₀ (by positivity) h₁ 44)
      (pow_le_pow_left₀ (by positivity) h₂ 44) (by positivity) (pow_nonneg (by linarith) _)).trans ?_
    rw [← pow_add]
    exact pow_le_pow_right₀ he (by decide)

theorem smoothDenominator_pos (k : Mode) : 0 < smoothDenominator k :=
  lt_of_lt_of_le (pow_pos (zero_lt_one.trans_le (energy_ge k)) _) (smoothDenominator_bounds k).1

private theorem lp_squares (x : Fourier) : Summable (fun k : Mode => ‖x k‖^2) := by
  simpa using (lp.memℓp x).summable (show 0 < (2 : ℝ≥0∞).toReal by norm_num)

theorem smoothEntry_summable (x : Fourier) : Summable (smoothEntry x) := by
  apply (lp_squares x).of_nonneg_of_le
  · intro k
    unfold smoothEntry
    have := zero_lt_one.trans_le (energy_ge k)
    have := smoothDenominator_pos k
    positivity
  · intro k
    exact mul_le_of_le_one_left (sq_nonneg _)
      ((div_le_one (smoothDenominator_pos k)).mpr (smoothDenominator_bounds k).1)

/-- The smoothed Hilbert--Schmidt norm dominates the H⁻⁹⁴ norm. -/
theorem norm94_le_smoothHSsq (x : Fourier) : ‖to94 x‖ ^ 2 ≤ smoothHSsq x := by
  have heq : ‖to94 x‖ ^ 2 = ∑' k : Mode, ‖to94 x k‖ ^ 2 := by
    simpa using lp.norm_rpow_eq_tsum (show 0 < (2 : ℝ≥0∞).toReal by norm_num) (to94 x)
  rw [heq]
  refine (lp_squares _).tsum_le_tsum (fun k => ?_) (smoothEntry_summable x)
  have he := zero_lt_one.trans_le (energy_ge k)
  rw [to94, lower_apply, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (factor_pos _ _).le, mul_pow, factor,
    Real.sq_sqrt (Real.rpow_nonneg he.le _), Real.rpow_neg he.le]
  unfold smoothEntry
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [show (78 : ℝ) = ↑(78 : ℕ) by norm_num, Real.rpow_natCast, ← one_div,
    div_le_div_iff₀ (pow_pos he 78) (smoothDenominator_pos k), one_mul, ← pow_add]
  exact (smoothDenominator_bounds k).2

theorem smoothEntry_kernel16 (R : UnitTorusOperator) (k : Mode) :
    smoothEntry (kernel16 R) k =
      ‖torusOperatorKernelCoeff R k.1 k.2‖^2 / smoothDenominator k := by
  have he := zero_lt_one.trans_le (energy_ge k)
  rw [smoothEntry, kernel16_apply, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (factor_pos _ _).le, mul_pow, factor,
    Real.sq_sqrt (Real.rpow_nonneg he.le _), Real.rpow_neg he.le]
  rw [show (16 : ℝ) = ↑(16 : ℕ) by norm_num, Real.rpow_natCast]
  have hd := smoothDenominator_pos k
  field_simp
  ring

end Smoothing

/-- The nonzero-test continuation criterion controls the mass for each
fixed probe. The auxiliary moment estimate then gives escape of the whole law. -/
theorem quadratic_escape_of_paths (μ : ℕ → Law) (P : Measure W) [IsProbabilityMeasure P]
    (q : Fourier → W → ℝ) (hq : Measurable (Function.uncurry q))
    {C : ℝ} (hC : 1 ≤ C)
    (hm : ∀ n, ∀ᵐ x ∂(μ n : Measure Fourier), ProbeMoments P (q x) ‖to94 x‖ C)
    {m : ℕ → ℝ} (hdiv : Tendsto (fun n => |m n|) atTop atTop)
    (hr : ∀ᵐ w ∂P, ∃ A η c : ℝ, 0 < A ∧ 0 < η ∧ 0 < c ∧
      Paths.Reaches A η c m (fun n => probeTest (μ n) q w)) :
    Tendsto (fun n => score (μ n)) atTop (𝓝 0) := by
  refine quadratic_escape μ P q hq hC hm ?_
  filter_upwards [hr] with w hw
  obtain ⟨A, η, c, hA, hη, hc, h⟩ := hw
  exact Paths.test_escape hA hη hc h (fun n => integral_nonneg fun _ => quadraticDetector_nonneg _) hdiv

end Critical
