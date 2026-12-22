import Critical.TangentDuoSpinPrice

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.FlatBoard
open Critical.Tangent.FreeSum Critical.Tangent Shot
set_option maxHeartbeats 420000
variable {A β E θ H D₀ r : ℝ}

theorem spin_small_cell (hq : Shortage A θ D₀) (ht : θ ≤ 1/100000000) :
    cellPrice A D₀ ≤ A := by
  refine le_trans (b:=Critical.Tangent.FreeSum.allowance A θ)
    (by linarith only [hq.cash,show 0 ≤ cellPrice A D₀ by unfold cellPrice; positivity]) ?_
  unfold Critical.Tangent.FreeSum.allowance
  exact (Real.rpow_le_rpow_of_exponent_le hq.large
    (by linarith only [ht] : θ/128 ≤ 1)).trans_eq (Real.rpow_one _)

theorem spin_small_scale (hn : 64 ≤ A) (hβ : 0 < β) (hf : (4/β)^4 ≤ A)
    (hr : 0 < r) (ha : r ≤ Real.exp (-β*A))
    (hw : cellPrice A D₀ ≤ A) (hd : 0 ≤ D₀*Real.log A)
    (hH : 0 ≤ H) (hD : E ≤ H) :
    D₀*Real.log A*r ≤ 1/2 ∧
      11*r*(2*(D₀*Real.log A))^4*(2*E + H) ≤ A^(-1/7:ℝ)*H := by
  have hn' : 1 ≤ A := by linarith
  have hp := zero_lt_one.trans_le hn'
  have h₀ : A^3 ≤ Real.exp (β*A) := by
    have hx : β*A/4 ≤ Real.exp (β*A/4) := by linarith only [Real.add_one_le_exp (β*A/4)]
    have he := pow_le_pow_left₀ (by positivity) hx 4
    rw [←Real.exp_nat_mul,show (↑(4:ℕ):ℝ)*(β*A/4) = β*A by push_cast; ring] at he
    refine le_trans ?_ he
    apply le_of_mul_le_mul_left _ (show 0 < (4/β)^4 by positivity)
    rw [←mul_pow,show (4/β)*(β*A/4) = A by field_simp; ring]
    exact (mul_le_mul_of_nonneg_right hf (by positivity : 0 ≤ A^3)).trans_eq (by ring)
  have he : r*A^3 ≤ 1 := by
    rw [neg_mul,Real.exp_neg] at ha
    exact (mul_le_mul ha h₀ (by positivity) (by positivity)).trans_eq (inv_mul_cancel₀ (Real.exp_pos _).ne')
  have h₁ : 33*r*A ≤ A⁻¹ := by
    rw [← one_div,le_div_iff₀ hp]
    refine le_trans ?_ he
    linarith only [mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ r*A^2),mul_pos hr (sq_pos_of_pos hp)]
  have h₂ : (2*(D₀*Real.log A))^4 ≤ A := by
    exact (pow_le_pow_left₀ (by positivity)
      (by linarith only [le_abs_self (D₀*Real.log A)] : 2*(D₀*Real.log A) ≤
        2*(|D₀*Real.log A|+1)) 4).trans hw
  constructor
  · have hl : D₀*Real.log A ≤ A := by
      by_cases hl : D₀*Real.log A ≤ 1
      · exact hl.trans hn'
      refine le_trans ?_ h₂
      have hm : 1 ≤ 2*(D₀*Real.log A) := by linarith only [not_le.mp hl]
      rw [pow_succ]
      exact (by linarith only [hd] : D₀*Real.log A ≤ 2*(D₀*Real.log A)).trans
        (le_mul_of_one_le_left (zero_le_one.trans hm) (one_le_pow₀ hm))
    have hu := h₁.trans (inv_le_one_of_one_le₀ hn')
    linarith only [hu,mul_le_mul_of_nonneg_right hl hr.le]
  refine (mul_le_mul_of_nonneg_left (show 2*E+H ≤ 3*H by linarith only [hD])
    (by positivity : 0 ≤ 11*r*(2*(D₀*Real.log A))^4)).trans ?_
  refine le_trans (b:=(33*r*A)*H) ?_ ?_
  · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₂
      (by positivity : 0 ≤ 11*r)) (by positivity : 0 ≤ 3*H)).trans_eq (by ring)
  refine mul_le_mul_of_nonneg_right (h₁.trans ?_) hH
  rw [←Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le hn' (by norm_num)

theorem spin_small_tail (hn : 64 ≤ A)
    (hw : cellPrice A D₀ ≤ A) (hH : 0 ≤ H)
    (hr : Reading.report_bound.choose * (4/β^2) ≤ Real.exp A)
    (c : ℝ) :
    9*(2*Shot.readingCost (D₀*Real.log A)*(4/β^2))*(Real.exp ((c+52)*A)*H) *
      Real.exp (-((c+62)*A)) ≤ A^(-1/7:ℝ)*H/2 := by
  have hn' : 1 ≤ A := by linarith only [hn]
  have hp := zero_lt_one.trans_le hn'
  have hx : Shot.readingCost (D₀*Real.log A)*(4/β^2) ≤ Real.exp A*Real.exp A := by
    have hm : (2*(|D₀ * Real.log A| + 1))^4 ≤ Real.exp A :=
      le_trans hw (by linarith only [Real.add_one_le_exp A])
    rw [Shot.readingCost,mul_right_comm]
    exact mul_le_mul hr hm (by positivity) (Real.exp_pos _).le
  have h₁ : 36 ≤ Real.exp (5*A) := by linarith only [hn,Real.add_one_le_exp (5*A)]
  have h₂ : Real.exp (-(3*A)) ≤ A^(-1/7:ℝ) := by
    rw [Real.exp_neg]
    refine (inv_anti₀ hp (show A ≤ Real.exp (3*A) by linarith only [hp,Real.add_one_le_exp (3*A)])).trans ?_
    rw [←Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hn' (by norm_num)
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<2)]
  calc
    _ = 36*(Shot.readingCost (D₀*Real.log A)*(4/β^2))*Real.exp ((c+52)*A)*
        Real.exp (-((c+62)*A))*H := by ring
    _ ≤ Real.exp (5*A)*(Real.exp A*Real.exp A)*Real.exp ((c+52)*A)*
        Real.exp (-((c+62)*A))*H := by
      have hh := Shot.readingCost_pos (D₀*Real.log A)
      gcongr
    _ = Real.exp (-(3*A))*H := by simp only [←Real.exp_add]; ring_nf
    _ ≤ _ := mul_le_mul_of_nonneg_right h₂ hH

end Critical.Shield.Method.Vary.Gauge.FlatBoard
