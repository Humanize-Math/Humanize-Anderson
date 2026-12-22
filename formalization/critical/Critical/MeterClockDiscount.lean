import Critical.MeterRatios
import Critical.MeterFaceGain

/-! A single exponent pays for the denominator and determinant losses
in the observational comparison. -/
noncomputable section
namespace Critical.Shield.Method
open TwoLoop.Return Filter
set_option maxHeartbeats 230000

theorem clock_discount {c : ℝ} (hc : 0 < c) :
    ∀ᶠ N in atTop, let u := Real.exp (-(c*N))
      2*u ≤ 1/64 ∧ 2*u ≤ Real.exp (-(c/4*N)) ∧
      (36*(2*u)*(8*N)+2*u*(8*N)^2)/d₀ ≤ Real.exp (-(c/4*N)) := by
  filter_upwards [linear_exp_discount hc (1024/d₀),linear_exp_discount (half_pos hc) 1,
    eventually_ge_atTop (1:ℝ)] with N h₁ h₂ hn
  intro u
  have hn' := zero_lt_one.trans_le hn
  have hd := d₀_range.1
  have hu : 0 < u := Real.exp_pos _
  have hx : 128*u ≤ Real.exp (-(c/2*N)) := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hu.le) h₁
    exact (show 128 ≤ 1024/d₀ from (le_div_iff₀ hd).mpr
      (by linarith only [d₀_range.2])).trans
        (le_mul_of_one_le_right (by positivity) hn)
  have hy : Real.exp (-(c/2*N)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  rw [one_mul,show c/2/2 = c/4 by ring] at h₂
  refine ⟨by linarith only [hx,hy],?_,?_⟩
  · exact (show 2*u ≤ Real.exp (-(c/2*N)) by linarith only [hu,hx]).trans
      ((le_mul_of_one_le_left (Real.exp_pos _).le hn).trans h₂)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left h₁ hn'.le).trans h₂)
  change _ ≤ N * (1024/d₀*N*u)
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ hd.le
  linarith only [mul_le_mul_of_nonneg_left hn (mul_pos hu hn').le,mul_pos hu hn']

end Critical.Shield.Method
