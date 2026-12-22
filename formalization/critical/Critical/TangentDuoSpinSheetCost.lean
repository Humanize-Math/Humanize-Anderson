import Critical.TangentDuoSpinTariff

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.FlatBoard
open Critical.Tangent.FreeSum Critical.Tangent Shot
open Filter
set_option maxHeartbeats 420000
variable {A β H D₀ : ℝ}

theorem sheet_growth : ∀ᶠ A : ℝ in atTop, 4*A^260 ≤ Real.exp A := by
  filter_upwards [(Real.tendsto_exp_div_pow_atTop 260).eventually
    (eventually_ge_atTop (4:ℝ)),eventually_gt_atTop (0:ℝ)] with A h ha
  exact (le_div_iff₀ (pow_pos ha 260)).mp h

theorem spin_sheet_cost (hn : 64 ≤ A) (hl : 4*A^260 ≤ Real.exp A)
    (hw : cellPrice A D₀ ≤ A) (hH : 0 ≤ H)
    (hr : Reading.report_bound.choose * (4/β^2) ≤ Real.exp A)
    (c : ℝ) :
    9*(2*Shot.readingCost (D₀*Real.log A)*(4/β^2))*(Real.exp ((c+52)*A)*H) *
      Real.exp (-((c+62)*A)) ≤ A^(-63:ℝ)*H := by
  have hn' : 1 ≤ A := by linarith only [hn]
  have hp := zero_lt_one.trans_le hn'
  have hx : Shot.readingCost (D₀*Real.log A)*(4/β^2) ≤ Real.exp A*Real.exp A := by
    have hm : (2*(|D₀ * Real.log A| + 1))^4 ≤ Real.exp A :=
      le_trans hw (by linarith only [Real.add_one_le_exp A])
    rw [Shot.readingCost,mul_right_comm]
    exact mul_le_mul hr hm (by positivity) (Real.exp_pos _).le
  have h₁ : 18 ≤ Real.exp (5*A) := by linarith only [hn,Real.add_one_le_exp (5*A)]
  have h₂ : Real.exp (-(3*A)) ≤ A^(-63:ℝ) := by
    rw [Real.exp_neg,show (-63:ℝ) = -((63:ℕ):ℝ) by norm_num,
      Real.rpow_neg hp.le,Real.rpow_natCast]
    have h₃ : A^63 ≤ A^260 := pow_le_pow_right₀ hn' (by decide)
    exact inv_anti₀ (pow_pos hp _) ((h₃.trans
      (le_mul_of_one_le_left (pow_nonneg hp.le 260) (by norm_num : (1:ℝ) ≤ 4))).trans
      (hl.trans (Real.exp_le_exp.mpr (by linarith only [hn]))))
  calc
    _ = 18*(Shot.readingCost (D₀*Real.log A)*(4/β^2))*Real.exp ((c+52)*A)*
        Real.exp (-((c+62)*A))*H := by ring
    _ ≤ Real.exp (5*A)*(Real.exp A*Real.exp A)*Real.exp ((c+52)*A)*
        Real.exp (-((c+62)*A))*H := by
      have hh := Shot.readingCost_pos (D₀*Real.log A)
      gcongr
    _ = Real.exp (-(3*A))*H := by simp only [←Real.exp_add]; ring_nf
    _ ≤ _ := mul_le_mul_of_nonneg_right h₂ hH

end Critical.Shield.Method.Vary.Gauge.FlatBoard
