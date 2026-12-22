import Critical.TransitArcLoopClose
import Critical.LinearDerivative
import Critical.LinearJump

noncomputable section
namespace Critical.Tangent.Cubic.Feed
open Origin LinearFlow Set
set_option maxHeartbeats 320000

variable {N K d e b v R₀ R₁ r t : ℝ}
local notation "H" => Origin.root N

namespace Scalar

/-- All variances and their directional derivatives are unscaled here.
Only the derivative of the reciprocal clock is divided by N. -/
def clock (N d e b v : ℝ) : ℝ := LinearFlow.variation d e b v / N

structure Range (K N d e b : ℝ) : Prop where
  large : 1 ≤ K
  positive : 0 < d
  inverse : 1/d ≤ K
  slope : |e| ≤ K
  regular : 0 < b
  floor : 1/b ≤ K*N

def residual (N r u : ℝ) :=
  1/(N*Origin.root N^4)*(1/N + Real.exp (r-u))

theorem cancel (hn : 0 < N) (hd : 0 < d) (hb : 0 < b) :
    rate d e b v R₀ R₁ / N =
      -((1/d)*(1/b)^2/N)*(R₁ + e*(1/d)*R₀) -
        2*clock N d e b v*(1/b)*R₀ := by
  unfold clock rate LinearFlow.variation
  field_simp
  ring

theorem affine (hn : 0 < N) (h : Range K N d e b) (v R₀ R₁ : ℝ) :
    |rate d e b v R₀ R₁ / N| ≤
      2*K^5*(1+|clock N d e b v|)*N*(|R₀|+|R₁|) := by
  have hd := h.positive
  have hb := h.regular
  have hk := zero_lt_one.trans_le h.large
  have h₁ := h.inverse
  have h₂ := h.floor
  have h₃ := h.slope
  rw [cancel hn hd hb]
  let z := |clock N d e b v|
  have hz : 0 ≤ z := abs_nonneg _
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_neg,abs_of_pos (by positivity : 0 < (1/d)*(1/b)^2/N)]
  refine le_trans (b:=(K*(K*N)^2/N)*(|R₁|+K*K*|R₀|) + 2*z*(K*N)*|R₀|) ?_ ?_
  · rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),
      abs_of_pos (by positivity : 0 < 1/b)]
    refine add_le_add (mul_le_mul ?_ ((abs_add_le _ _).trans ?_) (abs_nonneg _)
      (by positivity)) ?_
    · gcongr
    · rw [abs_mul,abs_mul,abs_of_pos (by positivity : 0 < 1/d)]
      gcongr
    · change 2*z*(1/b)*|R₀| ≤ _
      gcongr
  rw [show K*(K*N)^2/N = K^3*N by field_simp;ring]
  have h₄ : K^3 ≤ K^5 := pow_le_pow_right₀ h.large (by decide)
  have h₅ : K ≤ K^5 := le_self_pow₀ h.large (by decide)
  calc
    _ = K^3*N*|R₁| + K^5*N*|R₀| + 2*z*K*N*|R₀| := by ring
    _ ≤ K^5*N*|R₁| + K^5*N*|R₀| + 2*z*K^5*N*|R₀| := by gcongr
    _ ≤ _ := by
      change _ ≤ 2*K^5*(1+z)*N*(|R₀|+|R₁|)
      linarith only [show 0 ≤ K^5*N*|R₁| by positivity,show 0 ≤ K^5*N*|R₀| by positivity,
        show 0 ≤ z*K^5*N*|R₁| by positivity]

end Scalar
end Critical.Tangent.Cubic.Feed
