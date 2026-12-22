import Critical.ClockTwistIntegral

/-! Fourth differences are bounded by the supremum of the fourth derivative on a line. -/
noncomputable section
namespace Critical.TwoLoop.Quadrature
open PAM4D FixedMass Modes MeasureTheory Set Matrix
set_option maxHeartbeats 550000

variable {G : KineticMatrix} {t v d : ℝ}

namespace Twist




def forward (f : ℝ → ℝ) (x : ℝ) := f (x+1) - f x

theorem forward_deriv {f g : ℝ → ℝ} (h : ∀ x, HasDerivAt f (g x) x) (x : ℝ) :
    HasDerivAt (forward f) (forward g x) x := by
  have he := (h (x+1)).comp x ((hasDerivAt_id' x).add_const 1)
  rw [mul_one] at he
  exact he.sub (h x)

theorem forward_bound {f g : ℝ → ℝ} {M : ℝ} (h : ∀ x, HasDerivAt f (g x) x)
    (hb : ∀ x, |g x| ≤ M) (x : ℝ) : |forward f x| ≤ M := by
  have hh (y : ℝ) (_ : y ∈ univ) : ‖deriv f y‖ ≤ M := by
    rw [(h y).deriv,Real.norm_eq_abs]
    exact hb y
  have he := (convex_univ (𝕜:=ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun z _ => (h z).differentiableAt) hh (mem_univ x) (mem_univ (x+1))
  simpa only [Real.norm_eq_abs,add_sub_cancel_left,abs_one,mul_one] using he

theorem fourth_bound {f g h i j : ℝ → ℝ} {M : ℝ}
    (h₁ : ∀ x, HasDerivAt f (g x) x) (h₂ : ∀ x, HasDerivAt g (h x) x)
    (h₃ : ∀ x, HasDerivAt h (i x) x) (h₄ : ∀ x, HasDerivAt i (j x) x)
    (hb : ∀ x, |j x| ≤ M) :
    |f 2 + f (-2) - 4*(f 1+f (-1)) + 6*f 0| ≤ M := by
  have he := forward_bound (forward_deriv (forward_deriv (forward_deriv h₁)))
    (forward_bound (forward_deriv (forward_deriv h₂))
      (forward_bound (forward_deriv h₃) (forward_bound h₄ hb))) (-2)
  norm_num [forward] at he
  refine le_trans (le_of_eq ?_) he
  congr 1
  ring

theorem gaussian_price {x a b : ℝ} (hx : 0 ≤ x) (hb : 0 ≤ b) (ha : a^2 ≤ 4*b*x) :
    |(a^4-12*b*a^2+12*b^2)*Real.exp (-x)| ≤ 200*b^2 := by
  have h₁ : x*Real.exp (-x) ≤ 1 := by
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),one_mul]
    linarith only [Real.add_one_le_exp x]
  have h₂ : x^2*Real.exp (-x) ≤ 4 := by
    have hu := pow_le_pow_left₀ (div_nonneg hx (by norm_num : (0:ℝ) ≤ 2))
      (le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp (x/2))) 2
    rw [← Real.exp_nat_mul,show (↑(2:ℕ):ℝ)*(x/2) = x by push_cast; ring] at hu
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
    linarith only [hu]
  have he : a^4*Real.exp (-x) ≤ 64*b^2 := by
    rw [show (4:ℕ) = 2*2 by decide,pow_mul]
    linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg a) ha 2)
      (Real.exp_pos (-x)).le,mul_le_mul_of_nonneg_left h₂ (sq_nonneg b)]
  have he' : b*a^2*Real.exp (-x) ≤ 4*b^2 := by
    linarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ha (Real.exp_pos (-x)).le)
      hb,mul_le_mul_of_nonneg_left h₁ (sq_nonneg b)]
  rw [abs_le]
  constructor <;> linarith only [he,he',sq_nonneg b,
    mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)) (sq_nonneg b),
    show 0 ≤ b*a^2*Real.exp (-x) by positivity,show 0 ≤ a^4*Real.exp (-x) by positivity,
    show 0 ≤ b^2*Real.exp (-x) by positivity]

end Twist
end Critical.TwoLoop.Quadrature
