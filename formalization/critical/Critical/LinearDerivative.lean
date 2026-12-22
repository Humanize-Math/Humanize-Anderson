import Critical.Coordinates
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.GCongr

/-! Section 8. The inverse covariance variation along the logarithmic
radius. The leading Riccati flow and its metric variation cancel, so
the bound only charges the absolute residuals of the two equations. -/
noncomputable section
namespace Critical.LinearFlow
set_option maxHeartbeats 420000

def variation (d e b v : ℝ) := -v/(d*b^2) - e/(d^2*b)

def rate (d e b v R₀ R₁ : ℝ) :=
  -R₁/(d*b^2) + 2*v*R₀/(d*b^3) + e*R₀/(d^2*b^2)

theorem variation_deriv {d e t R₀ R₁ : ℝ} {b v : ℝ → ℝ}
    (hd : 0 < d) (hb : 0 < b t)
    (h₀ : HasDerivAt b (d*b t^2 + R₀) t)
    (h₁ : HasDerivAt v (2*d*b t*v t + e*b t^2 + R₁) t) :
    HasDerivAt (fun s => variation d e (b s) (v s)) (rate d e (b t) (v t) R₀ R₁) t := by
  unfold variation rate
  convert Coordinates.variation_flow hd hb h₀ h₁ using 1
  ring

theorem variation_bound {K d e q b v R₀ R₁ : ℝ}
    (hK : 1 ≤ K) (hd : 0 < d) (hi : 1/d ≤ K) (he : |e| ≤ K)
    (hq : 0 < q) (hb : 0 < b) (hj : 1/b ≤ K/q) (hv : |v| ≤ K*q) :
    |rate d e b v R₀ R₁| ≤ 4*K^5*(|R₀|+|R₁|)/q^2 := by
  have hk := zero_lt_one.trans_le hK
  calc
    _ ≤ |-R₁/(d*b^2)| + |2*v*R₀/(d*b^3)| + |e*R₀/(d^2*b^2)| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ = |R₁| * (1/d)*(1/b)^2 + 2*|v| * |R₀| * (1/d)*(1/b)^3 +
        |e| * |R₀| * (1/d)^2*(1/b)^2 := by
      simp only [abs_div,abs_mul,abs_pow,abs_neg,abs_of_pos hd,abs_of_pos hb,
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      field_simp
    _ ≤ |R₁| * K*(K/q)^2 + 2*(K*q)*|R₀| * K*(K/q)^3 + K*|R₀| * K^2*(K/q)^2 := by
      gcongr
    _ = (K^3*|R₁|+3*K^5*|R₀|)/q^2 := by
      field_simp
      ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      have hp := mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ hK (show 3 ≤ 5 by decide)) (abs_nonneg R₁)
      linarith only [hp,mul_nonneg (pow_nonneg hk.le 5) (abs_nonneg R₀),
        mul_nonneg (pow_nonneg hk.le 5) (abs_nonneg R₁)]

end Critical.LinearFlow

