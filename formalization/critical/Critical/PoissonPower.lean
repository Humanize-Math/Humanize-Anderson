import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Rotating a Herglotz function and shifting to the right by a positive
constant keeps the principal power in the open slit plane, including
at zeros of the original function. -/
noncomputable section
namespace Critical.Poisson
open Complex
open scoped Real
set_option maxHeartbeats 440000

def exponent (n : ℝ) := 1-1/n

theorem exponent_pos {n : ℝ} (hn : 1 < n) : 0 < exponent n :=
  sub_pos.mpr ((div_lt_one (zero_lt_one.trans hn)).mpr hn)

theorem exponent_le {n : ℝ} (hn : 1 < n) : exponent n ≤ 1 :=
  sub_le_self _ (div_nonneg zero_le_one (zero_lt_one.trans hn).le)

theorem power_lower {n : ℝ} (hn : 1 < n) {z : ℂ} (hz : 0 ≤ z.re) :
    1/n * ‖z‖ ^ exponent n ≤ (z ^ (exponent n:ℂ)).re := by
  have hn' := zero_lt_one.trans hn
  have hl := Real.le_sin_mul (show 0 ≤ 1/n by positivity)
    ((div_le_one hn').mpr hn.le)
  rw [← Real.cos_pi_div_two_sub,show π/2-π/2*(1/n) = π/2*exponent n by
    unfold exponent; ring] at hl
  have hu : π/2*exponent n ≤ π :=
    (mul_le_of_le_one_right Real.pi_div_two_pos.le (exponent_le hn)).trans
      (half_le_self Real.pi_pos.le)
  rw [Complex.cpow_ofReal_re,mul_comm (1/n),← Real.cos_abs (arg z * exponent n)]
  refine mul_le_mul_of_nonneg_left (hl.trans
    (Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hu ?_)) (Real.rpow_nonneg (norm_nonneg _) _)
  rw [abs_mul,abs_of_pos (exponent_pos hn)]
  exact mul_le_mul_of_nonneg_right (Complex.abs_arg_le_pi_div_two_iff.mpr hz)
    (exponent_pos hn).le

def rotate (g : ℝ) (z : ℂ) := ((1/g:ℝ):ℂ) - I*z

theorem rotate_right {g : ℝ} (hg : 0 < g) {z : ℂ} (hz : 0 ≤ z.im) :
    0 < (rotate g z).re := by
  rw [rotate,Complex.sub_re,Complex.I_mul_re,Complex.ofReal_re,sub_neg_eq_add]
  exact add_pos_of_pos_of_nonneg (by positivity) hz

theorem rotate_norm {g : ℝ} (hg : 0 < g) {z : ℂ} (hz : 0 ≤ z.im) :
    ‖z‖ ≤ ‖rotate g z‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [Complex.sq_norm,Complex.normSq_apply,rotate,Complex.sub_re,Complex.sub_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_mul_re,Complex.I_mul_im,sub_neg_eq_add,zero_sub]
  nlinarith only [sq_nonneg (1/g),mul_nonneg (show 0 ≤ 1/g by positivity) hz]

def positivePart (n g : ℝ) (F : ℂ → ℂ) (z : ℂ) :=
  (rotate g (F z))^(exponent n:ℂ)

variable {F : ℂ → ℂ} {n g : ℝ}

theorem part_diff (hd : ∀ z : ℂ, 0 < z.im → DifferentiableAt ℂ F z)
    (hp : ∀ z : ℂ, 0 ≤ z.im → 0 ≤ (F z).im)
    (n : ℝ) (hg : 0 < g) (z : ℂ) (hz : 0 < z.im) :
    DifferentiableAt ℂ (positivePart n g F) z := by
  have h : DifferentiableAt ℂ (fun z => rotate g (F z)) z :=
    (differentiableAt_const _).sub ((differentiableAt_const _).mul (hd z hz))
  exact h.cpow_const (Or.inl (rotate_right hg (hp z hz.le)))

theorem part_cont (hc : ContinuousOn F {z : ℂ | 0 ≤ z.im})
    (hp : ∀ z : ℂ, 0 ≤ z.im → 0 ≤ (F z).im)
    (n : ℝ) (hg : 0 < g) :
    ContinuousOn (positivePart n g F) {z : ℂ | 0 ≤ z.im} := by
  have h : ContinuousOn (fun z => rotate g (F z)) {z : ℂ | 0 ≤ z.im} :=
    continuousOn_const.sub (continuousOn_const.mul hc)
  exact h.cpow_const (fun z hz => Or.inl (rotate_right hg (hp z hz)))

theorem part_lower (hn : 1 < n) (hg : 0 < g)
    {z : ℂ} (hz : 0 ≤ (F z).im) :
    1/n * ‖F z‖^exponent n ≤ (positivePart n g F z).re := by
  have hn' := zero_lt_one.trans hn
  exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _)
    (rotate_norm hg hz) (exponent_pos hn).le) (by positivity : 0 ≤ 1/n)).trans
      (power_lower hn (rotate_right hg hz).le)

theorem part_upper (hn : 1 < n) (hg : 0 < g) (hi : ‖F I‖ ≤ 1/g) :
    (positivePart n g F I).re ≤ 2*(1/g)^exponent n := by
  have hu : ‖rotate g (F I)‖ ≤ 2*(1/g) := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
    linarith only [hi]
  apply (Complex.re_le_norm _).trans
  rw [positivePart,Complex.norm_cpow_real]
  refine (Real.rpow_le_rpow (norm_nonneg _) hu (exponent_pos hn).le).trans ?_
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity)]
  exact mul_le_mul_of_nonneg_right
    ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (exponent_le hn)).trans_eq (Real.rpow_one _)) (by positivity)

end Critical.Poisson

