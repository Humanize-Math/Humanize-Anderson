import Critical.ShortRate

/-! Payment of the short-test error at frequency 1/N. -/
noncomputable section
namespace Critical.ShortTest
open Filter Topology
set_option maxHeartbeats 1300000

private theorem twice (x : ℝ) : Real.exp (2*x) = Real.exp x ^ 2 := by
  rw [two_mul,Real.exp_add,sq]

theorem eventual_price {β ξ a r d : ℝ} (hβ : 0 < β) (ha : 0 < a) (hd : 0 < d)
    (hr : 50*β < r) (hr' : r < 1) (hx : ξ ≤ r) (C D T F : ℝ) (hf : 0 ≤ F) :
    ∀ᶠ N : ℝ in atTop, ∀ H A p : ℝ, H ≤ Real.exp (100*β*N) →
    A ≤ Real.exp (100*β*N) → p ≤ (N⁻¹)^12 →
    let w := Real.exp (-r*N)
    let σ := Real.exp (-20*β*N)
    4*|N⁻¹|^3 / w^2 *
      ((σ/Real.exp (6*N)^2 + σ/Real.exp (6*N)^2)*T +
        (σ * (4 * Real.exp (2*ξ*N)) * (C * Real.exp (4*β*N)) + H + A)*(F*w^4)) +
      D*Real.exp (-a*N) * 2 + p * 2 ≤ d/12*(N⁻¹)^11 := by
  have hc : 0 < d/60 := by positivity
  filter_upwards [
    exp_payment (8*T) (12+20*β-2*r) (by linarith) 8 hc,
    exp_payment (16*F*C) (2*r+16*β-2*ξ) (by linarith) 8 hc,
    exp_payment (8*F) (2*r-100*β) (by linarith) 8 hc,
    exp_payment (2*D) a ha 11 hc,eventually_ge_atTop (120/d),eventually_ge_atTop (1:ℝ)]
    with N h₁ h₂ h₃ h₄ hn hN
  intro H A p hH hA hp w σ
  have hn' := zero_lt_one.trans_le hN
  have hw : 0 < w := Real.exp_pos _
  have he : 2*N⁻¹ ≤ d/60 := by
    rw [← div_eq_mul_inv,div_le_div_iff₀ hn' (by norm_num)]
    linarith only [(div_le_iff₀ hd).mp hn]
  have h₅ := mul_le_mul_of_nonneg_right he (pow_nonneg (inv_nonneg.mpr hn'.le) 11)
  let W := Real.exp (100*β*N)
  have hc₁ : 8*T*Real.exp (-(12+20*β-2*r)*N) = 4/w^2 *
      ((σ/Real.exp (6*N)^2 + σ/Real.exp (6*N)^2)*T) := by
    unfold w σ
    rw [show -(12+20*β-2*r)*N = -20*β*N - 2*(6*N) - 2*(-r*N) by ring,
      Real.exp_sub,Real.exp_sub,twice,twice]
    ring
  have hc₂ : 16*F*C*Real.exp (-(2*r+16*β-2*ξ)*N) =
      4*(σ*(4*Real.exp (2*ξ*N))*(C*Real.exp (4*β*N)))*(F*w^2) := by
    unfold w σ
    rw [show -(2*r+16*β-2*ξ)*N =
      -20*β*N + (2*ξ*N + (4*β*N + 2*(-r*N))) by ring,
      Real.exp_add,Real.exp_add,Real.exp_add,twice (-r*N)]
    ring
  have hc₃ : 8*F*Real.exp (-(2*r-100*β)*N) = 4*(W+W)*(F*w^2) := by
    unfold w W
    rw [show -(2*r-100*β)*N = 100*β*N + 2*(-r*N) by ring,
      Real.exp_add,twice (-r*N)]
    ring
  rw [hc₁] at h₁
  rw [hc₂] at h₂
  rw [hc₃] at h₃
  have hs := mul_le_mul_of_nonneg_right (add_le_add (add_le_add h₁ h₂) h₃)
    (pow_nonneg (inv_nonneg.mpr hn'.le) 3)
  rw [abs_of_pos (inv_pos.mpr hn')]
  refine (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (add_le_add (add_le_add le_rfl hH) hA) (by positivity))) (by positivity))
      le_rfl) (mul_le_mul_of_nonneg_right hp (by norm_num))).trans ?_
  change 4*(N⁻¹)^3 / w^2 * (_ + (_ + W + W)*(F*w^4)) + _ + _ ≤ _
  rw [mul_add,← mul_assoc (4*(N⁻¹)^3 / w^2) _ (F*w^4)]
  have hre (v : ℝ) : 4*(N⁻¹)^3 / w^2 * v * (F*w^4) =
      (4*v*(F*w^2))*(N⁻¹)^3 := by field_simp; ring
  rw [hre]
  refine le_trans (le_of_eq ?_) ((add_le_add (add_le_add hs h₄) h₅).trans_eq ?_)
  · ring
  · ring

end Critical.ShortTest
