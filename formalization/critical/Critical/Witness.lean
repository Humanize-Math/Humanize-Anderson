import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Probability.Distributions.Gaussian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Bounded tests of non-Gaussianity (Sections 2, 3 and 13).

A law at a real pole need not have moments. Only the two characteristic-function
values in the definition of `witness` are used for that law.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal ComplexConjugate

namespace Critical

/-- Bounded, translation-invariant test at frequencies `t` and `2*t`. -/
def witness (φ : ℝ → ℂ) (t : ℝ) : ℝ :=
  (φ (2 * t) * (star (φ t)) ^ 2).im

theorem witness_gaussian (m : ℝ) (v : ℝ≥0) (t : ℝ) :
    witness (charFun (gaussianReal m v)) t = 0 := by
  unfold witness
  rw [Complex.star_def, ← charFun_neg, sq, charFun_gaussianReal, charFun_gaussianReal,
    ← Complex.exp_add, ← Complex.exp_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_neg]
  have h : (2 * (t : ℂ) * m * Complex.I - v * (2 * (t : ℂ)) ^ 2 / 2 +
      ((-(t : ℂ) * m * Complex.I - v * (-(t : ℂ)) ^ 2 / 2) +
       (-(t : ℂ) * m * Complex.I - v * (-(t : ℂ)) ^ 2 / 2))) =
      ((-3 * v * t ^ 2 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [h, ← Complex.ofReal_exp, Complex.ofReal_im]

theorem not_gaussian_of_witness_neg {ν : Measure ℝ} {t : ℝ}
    (h : witness (charFun ν) t < 0) : ∀ (m : ℝ) (v : ℝ≥0), ν ≠ gaussianReal m v := by
  rintro m v rfl
  exact h.ne (witness_gaussian m v t)

private theorem mul_error {a b c d : ℂ} (ha : ‖a‖ ≤ 1) (hd : ‖d‖ ≤ 1) :
    ‖a*b - c*d‖ ≤ ‖a-c‖ + ‖b-d‖ := by
  rw [show a*b - c*d = (a-c)*d + a*(b-d) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) hd)
    (mul_le_of_le_one_left (norm_nonneg _) ha)

/-- Two values suffice, with the low-frequency error counted twice. -/
theorem witness_error {φ ψ : ℝ → ℂ} (hφ : ∀ s, ‖φ s‖ ≤ 1) (hψ : ∀ s, ‖ψ s‖ ≤ 1)
    (t : ℝ) : |witness ψ t - witness φ t| ≤ ‖ψ (2*t) - φ (2*t)‖ + 2 * ‖ψ t - φ t‖ := by
  unfold witness
  rw [← Complex.sub_im]
  have hφ' : ‖star (φ t)‖ ≤ 1 := by simpa using hφ t
  have hψ' : ‖star (ψ t)‖ ≤ 1 := by simpa using hψ t
  have hφ2 : ‖star (φ t) ^ 2‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) hφ'
  refine (Complex.abs_im_le_norm _).trans ((mul_error (hψ _) hφ2).trans ?_)
  refine add_le_add le_rfl ?_
  rw [sq, sq, two_mul, ← norm_star (ψ t - φ t), star_sub]
  exact mul_error hψ' hφ'

theorem witness_neg_of_close {φ ψ : ℝ → ℂ} {t d e : ℝ}
    (hφ : ∀ s, ‖φ s‖ ≤ 1) (hψ : ∀ s, ‖ψ s‖ ≤ 1)
    (h : witness φ t ≤ -d)
    (h1 : ‖ψ t - φ t‖ ≤ e) (h2 : ‖ψ (2*t) - φ (2*t)‖ ≤ e)
    (he : 3*e < d) : witness ψ t < 0 := by
  linarith [le_of_abs_le (witness_error hφ hψ t)]


/-- Global Taylor bound at order five. The global form allows integration
against an unbounded modified variable. -/
theorem witness_sin_bound (x : ℝ) :
    |Real.sin x - (x - x ^ 3 / 6)| ≤ 3 * |x| ^ 5 := by
  rcases le_total |x| 1 with hx | hx
  · have hb := Complex.exp_bound (x := (x : ℂ) * Complex.I) (n := 5)
      (by simpa using hx) (by decide)
    have h := (Complex.abs_im_le_norm _).trans hb
    norm_num [Finset.sum_range_succ, Nat.factorial, Complex.exp_ofReal_mul_I_im,
      pow_succ, Complex.mul_im, Complex.mul_re, Complex.div_im, Complex.normSq_apply] at h
    ring_nf at h ⊢
    rw [← sq_abs x] at h
    linarith [show 0 ≤ |x| ^ 5 by positivity]
  · have h1 : |x| ≤ |x| ^ 5 := by simpa using pow_le_pow_right₀ hx (show 1 ≤ 5 by decide)
    have h3 := pow_le_pow_right₀ hx (show 3 ≤ 5 by decide)
    refine (abs_sub _ _).trans ((add_le_add (Real.abs_sin_le_abs (x := x))
      (abs_sub x (x ^ 3 / 6))).trans ?_)
    rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    linarith [abs_nonneg x]

private theorem char_integrable (ν : Measure ℝ) [IsProbabilityMeasure ν] (s : ℝ) :
    Integrable (fun x : ℝ => Complex.exp (↑(s*x) * Complex.I)) ν := by
  refine (integrable_const (1 : ℝ)).mono' (Continuous.aestronglyMeasurable (by fun_prop)) (Filter.Eventually.of_forall ?_)
  intro x
  exact (Complex.norm_exp_ofReal_mul_I _).le

/-- Bounds for all lower absolute moments by the fifth moment and 1. -/
private theorem lower_moment {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (h : Integrable (fun x : ℝ => |x| ^ 5) ν) {k : ℕ} (hk : k ≤ 5) :
    Integrable (fun x : ℝ => x ^ k) ν ∧
    |∫ x, x^k ∂ν| ≤ 1 + ∫ x, |x| ^ 5 ∂ν := by
  have hi : Integrable (fun x : ℝ => 1 + |x| ^ 5) ν := (integrable_const _).add h
  have hb : ∀ᵐ x ∂ν, ‖x ^ k‖ ≤ 1 + |x| ^ 5 := by
    refine Filter.Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_pow]
    rcases le_total |x| 1 with hx | hx
    · exact (pow_le_one₀ (abs_nonneg x) hx).trans (le_add_of_nonneg_right (by positivity))
    · exact (pow_le_pow_right₀ hx hk).trans (le_add_of_nonneg_left (by norm_num))
  refine ⟨hi.mono' (by fun_prop) hb, ?_⟩
  have hm := norm_integral_le_of_norm_le hi hb
  simpa [integral_add (integrable_const _) h] using hm

private theorem centered_im {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (h : Integrable (fun x : ℝ => |x| ^ 5) ν) (hc : ∫ x, x ∂ν = 0)
    (s : ℝ) : |(charFun ν s).im + s^3 / 6 * (∫ x, x^3 ∂ν)| ≤
        3 * |s|^5 * (∫ x, |x| ^ 5 ∂ν) := by
  have hi : Integrable (fun x : ℝ => x) ν := by
    simpa using (lower_moment h (show 1 ≤ 5 by decide)).1
  have hj := (lower_moment h (show 3 ≤ 5 by decide)).1
  have hs : Integrable (fun x : ℝ => Real.sin (s*x)) ν := by
    simpa [← Complex.exp_ofReal_mul_I_im] using (char_integrable ν s).im
  have he : (charFun ν s).im = ∫ x, Real.sin (s*x) ∂ν := by
    rw [charFun_apply_real]
    simpa [Complex.ofReal_mul, ← Complex.exp_ofReal_mul_I_im] using
      (integral_im (char_integrable ν s)).symm
  have hm : |∫ x, Real.sin (s*x) - (s*x - s^3 / 6 * x^3) ∂ν| ≤
      ∫ x, 3 * |s|^5 * |x|^5 ∂ν := by
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (h.const_mul _) (Filter.Eventually.of_forall ?_)
    intro x
    rw [Real.norm_eq_abs, show s ^ 3 / 6 * x ^ 3 = (s*x)^3 / 6 by ring]
    simpa only [abs_mul, mul_pow, mul_assoc] using witness_sin_bound (s*x)
  have hh : Integrable (fun x : ℝ => s*x - s^3 / 6 * x^3) ν :=
    (hi.const_mul s).sub (hj.const_mul (s^3 / 6))
  rw [integral_sub hs hh,
      integral_sub (hi.const_mul _) (hj.const_mul _), integral_const_mul,
      integral_const_mul, integral_const_mul, hc, mul_zero, zero_sub, sub_neg_eq_add, ← he] at hm
  exact hm

private theorem re_bound {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (h : Integrable (fun x : ℝ => |x| ^ 5) ν) (s : ℝ) :
    1 - (charFun ν s).re ≤ s^2 / 2 * (1 + ∫ x, |x| ^ 5 ∂ν) := by
  obtain ⟨hj, hj'⟩ := lower_moment h (show 2 ≤ 5 by decide)
  have hs : Integrable (fun x : ℝ => Real.cos (s*x)) ν := by
    simpa [← Complex.exp_ofReal_mul_I_re] using (char_integrable ν s).re
  have he : (charFun ν s).re = ∫ x, Real.cos (s*x) ∂ν := by
    rw [charFun_apply_real]
    simpa [Complex.ofReal_mul, ← Complex.exp_ofReal_mul_I_re] using
      (integral_re (char_integrable ν s)).symm
  have hm : (∫ x, 1 - Real.cos (s*x) ∂ν) ≤ ∫ x, s^2 / 2 * x^2 ∂ν := by
    refine integral_mono ((integrable_const _).sub hs) (hj.const_mul _) ?_
    intro x
    dsimp
    linarith [Real.one_sub_sq_div_two_le_cos (x := s*x)]
  rw [integral_sub (integrable_const _) hs, integral_const_mul, ← he,
    integral_const] at hm
  simp only [show ν.real Set.univ = 1 by simp, one_smul] at hm
  exact hm.trans (mul_le_mul_of_nonneg_left (le_of_abs_le hj') (show 0 ≤ s^2 / 2 by positivity))

private theorem witness_linear_error {φ : ℝ → ℂ} (h : ∀ s, ‖φ s‖ ≤ 1) (t : ℝ) :
    |witness φ t - ((φ (2*t)).im - 2 * (φ t).im)| ≤
      4 * (1 - (φ t).re) * |(φ (2*t)).im| +
      2 * ((1 - (φ t).re) + (1 - (φ (2*t)).re)) * |(φ t).im| := by
  let a := φ t
  let b := φ (2*t)
  have ha := (Complex.abs_re_le_norm a).trans (h t)
  have hb := (Complex.abs_re_le_norm b).trans (h (2*t))
  have hs : a.re ^ 2 + a.im ^ 2 ≤ 1 := by
    rw [← Complex.sq_norm_sub_sq_re, add_comm, sub_add_cancel, pow_two]
    exact mul_le_of_le_one_left (norm_nonneg _) (h t) |>.trans (h t)
  have h1 : |a.re ^ 2 - a.im ^ 2 - 1| ≤ 4 * (1 - a.re) := by
    rw [abs_of_nonpos (by linarith [sq_nonneg a.im] : a.re ^ 2 - a.im ^ 2 - 1 ≤ 0)]
    linarith [sq_nonneg (1 - a.re)]
  have h2 : |1 - a.re * b.re| ≤ (1 - a.re) + (1 - b.re) := by
    rw [abs_of_nonneg (sub_nonneg.mpr (le_of_abs_le (by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) ha).trans hb) : a.re * b.re ≤ 1))]
    linarith [mul_nonneg (sub_nonneg.mpr (le_of_abs_le ha)) (sub_nonneg.mpr (le_of_abs_le hb))]
  have he : witness φ t - (b.im - 2*a.im) =
      (a.re ^ 2 - a.im ^ 2 - 1)*b.im + 2 * (1 - a.re*b.re) * a.im := by
    change (b * (star a)^2).im - _ = _
    simp only [sq, Complex.star_def, Complex.mul_im, Complex.mul_re, Complex.conj_re,
      Complex.conj_im]
    ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact add_le_add (mul_le_mul_of_nonneg_right h1 (abs_nonneg _))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by norm_num)) (abs_nonneg _))

/-- The order-five error requires a fifth moment only for this centered proxy law.
The estimate is obtained by expanding the two marginal characteristic functions. -/
theorem witness_centered_taylor {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (h : Integrable (fun x : ℝ => |x| ^ 5) ν) (hc : ∫ x, x ∂ν = 0)
    {t : ℝ} (ht : 0 ≤ t) (ht' : 2*t ≤ 1) :
    |witness (charFun ν) t + t^3 * (∫ x, x^3 ∂ν)| ≤
        200 * t^5 * (1 + ∫ x, |x| ^ 5 ∂ν)^2 := by
  let M := 1 + ∫ x, |x|^5 ∂ν
  let c := ∫ x, x^3 ∂ν
  let φ := charFun ν
  have hm : 1 ≤ M := le_add_of_nonneg_right (integral_nonneg (by intro x; positivity))
  have hm0 : 0 ≤ M := by linarith
  have h3 : |c| ≤ M := (lower_moment h (show 3 ≤ 5 by decide)).2
  have hi {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) : |(φ s).im| ≤ 4 * s^3 * M := by
    have hh : |(φ s).im + s^3 / 6 * c| ≤ 3 * s^5 * (M-1) := by
      simpa only [M, φ, c, abs_of_nonneg hs, add_sub_cancel_left] using centered_im h hc s
    have hp : |s ^ 3 / 6 * c| ≤ s ^ 3 / 6 * M := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ s^3 / 6)]
      exact mul_le_mul_of_nonneg_left h3 (by positivity)
    have hq : s^5 ≤ s^3 := pow_le_pow_of_le_one hs hs' (by decide)
    have he := abs_sub ((φ s).im + s^3 / 6 * c) (s^3 / 6 * c)
    rw [add_sub_cancel_right] at he
    have hq' := mul_le_mul_of_nonneg_right hq hm0
    have hu : 0 ≤ s^5 := by positivity
    have hv : 0 ≤ s^3*M := by positivity
    linear_combination he + hp + hh + 3 * hq' + 3 * hu + (5/6) * hv
  have hlin : |witness φ t - ((φ (2*t)).im - 2 * (φ t).im)| ≤
      84 * t^5 * M^2 := by
    refine (witness_linear_error (fun s => norm_charFun_le_one (μ := ν) s) t).trans ?_
    have hr : 1 - (φ t).re ≤ t^2 / 2 * M := re_bound h t
    have hr' : 1 - (φ (2*t)).re ≤ (2*t)^2 / 2 * M := re_bound h (2*t)
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hr (by norm_num : (0 : ℝ) ≤ 4))
      (hi (show 0 ≤ 2*t by positivity) ht') (abs_nonneg _) (by positivity)
    have h2 := mul_le_mul
      (mul_le_mul_of_nonneg_left (add_le_add hr hr') (by norm_num : (0 : ℝ) ≤ 2))
      (hi ht (by linarith)) (abs_nonneg _) (by positivity)
    exact (add_le_add h1 h2).trans_eq (by ring)
  have he (s : ℝ) (hs : 0 ≤ s) :
      |(φ s).im + s^3 / 6 * c| ≤ 3 * s^5 * (M-1) := by
    simpa only [M, φ, c, abs_of_nonneg hs, add_sub_cancel_left] using centered_im h hc s
  change |witness φ t + t^3 * c| ≤ 200 * t^5 * M^2
  have hm' : t^5 * (M-1) ≤ t^5 * M^2 :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  have hm'' : 0 ≤ t^5 * M^2 := by positivity
  obtain ⟨hl, hu⟩ := abs_le.mp hlin
  obtain ⟨hl₁, hu₁⟩ := abs_le.mp (he t ht)
  obtain ⟨hl₂, hu₂⟩ := abs_le.mp (he (2*t) (by positivity))
  rw [abs_le]
  constructor
  · linear_combination hl + 2 * hu₁ + hl₂ + 102 * hm' + 14 * hm''
  · linear_combination hu + 2 * hl₁ + hu₂ + 102 * hm' + 14 * hm''

/-- Translating the random variable has no effect, even when it lacks moments. -/
theorem witness_translate (ν : Measure ℝ) (a t : ℝ) :
    witness (charFun (ν.map (fun x => x-a))) t = witness (charFun ν) t := by
  have he (s : ℝ) : charFun (ν.map (fun x => x-a)) s =
      Complex.exp (-(s * (a : ℂ) * Complex.I)) * charFun ν s := by
    rw [charFun_apply_real, charFun_apply_real, integral_map
      (Measurable.aemeasurable (by fun_prop)) (Continuous.aestronglyMeasurable (by fun_prop)),
      ← integral_const_mul]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun x => ?_
    dsimp only
    rw [← Complex.exp_add, Complex.ofReal_sub]
    congr 1
    ring
  unfold witness
  rw [Complex.star_def, ← charFun_neg, ← charFun_neg, he, he,
    Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_ofNat, mul_pow]
  have hc : Complex.exp (-(2 * (t : ℂ) * a * Complex.I)) *
      (Complex.exp (-(-(t : ℂ) * a * Complex.I))) ^ 2 = 1 := by
    rw [sq, ← Complex.exp_add, ← Complex.exp_add]
    convert Complex.exp_zero using 2
    ring
  congr 1
  calc
    _ = (Complex.exp (-(2 * (t : ℂ) * a * Complex.I)) *
      (Complex.exp (-(-(t : ℂ) * a * Complex.I))) ^ 2) *
      (charFun ν (2 * t) * (charFun ν (-t)) ^ 2) := by ring
    _ = _ := by rw [hc, one_mul]

/-- The order `n⁻¹¹` at frequency `n⁻³`, expressed in the parameter `r = n⁻¹`.
The last inequality is the smallness condition absorbing the fifth-order error. -/
theorem witness_centered_scale {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (h : Integrable (fun x : ℝ => |x| ^ 5) ν) (hc : ∫ x, x ∂ν = 0)
    {r c : ℝ} (hr : 0 ≤ r) (ht : 2*r^3 ≤ 1) (h3 : c*r^2 ≤ ∫ x, x^3 ∂ν)
    (h5 : 400 * r^4 * (1 + ∫ x, |x| ^ 5 ∂ν)^2 ≤ c) :
    witness (charFun ν) (r^3) ≤ -(c/2 * r^11) := by
  have he := le_of_abs_le (witness_centered_taylor h hc (by positivity) ht)
  have he₃ := mul_le_mul_of_nonneg_left h3 (show 0 ≤ r ^ 9 by positivity)
  have he₅ := mul_le_mul_of_nonneg_left h5 (show 0 ≤ r ^ 11 by positivity)
  ring_nf at he he₃ he₅ ⊢
  linarith only [he, he₃, he₅]

end Critical

