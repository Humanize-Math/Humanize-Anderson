import Critical.TransitArcOriginRare

noncomputable section
namespace Critical.Tangent.Cubic.Warm
open Filter

variable {b β A C γ σ s : ℝ}

structure QuietBudget (β b A C γ : ℝ) : Prop where
  beta : 1/β ≤ Real.exp A
  grow : 3 ≤ Real.exp (b*A)
  decay : 100*Real.exp A^36*Real.exp (-(γ*A^2))*(5*Real.exp (C*A)) ≤ Real.exp (-(2*b)*A)

theorem quiet_budgets (hγ : 0 < γ) (hb : 0 < b) (β C : ℝ) :
    ∀ᶠ A in atTop, QuietBudget β b A C γ := by
  filter_upwards [eventually_ge_atTop (1/β),eventually_ge_atTop (2/b),
    eventually_ge_atTop ((37+C+2*b)/γ),eventually_ge_atTop (500:ℝ)] with A h₁ h₂ h₃ h₄
  have ha := Real.add_one_le_exp A
  refine ⟨by linarith only [h₁,ha],?_,?_⟩
  · linarith only [(div_le_iff₀ hb).mp h₂,Real.add_one_le_exp (b*A)]
  have he : 500 ≤ Real.exp A := by linarith only [ha,h₄]
  rw [←Real.exp_nat_mul,show ∀ x y z : ℝ, 100*x*y*(5*z) = 500*(x*y*z) by
    intro x y z; ring,← Real.exp_add,← Real.exp_add]
  refine (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le).trans ?_
  rw [←Real.exp_add,Real.exp_le_exp]
  push_cast
  linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hγ).mp h₃)
    (show 0 ≤ A by linarith only [h₄])]

theorem QuietBudget.price (h : QuietBudget β b A C γ)
    (hσ : 0 ≤ σ) (hs : 0 < s) (ht : s ≤ 1) :
    100*Real.exp A^36*Real.exp (-(γ*A^2))*(5*Real.exp (C*A)*σ) ≤
      σ*Real.exp (-(2*b)*A)/s^3 := by
  rw [←mul_assoc _ (5*Real.exp (C*A)) σ,mul_comm σ]
  exact (mul_le_mul_of_nonneg_right h.decay hσ).trans
    (le_div_self (by positivity) (by positivity) (pow_le_one₀ hs.le ht))

end Critical.Tangent.Cubic.Warm
