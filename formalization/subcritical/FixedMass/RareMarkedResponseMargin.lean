import FixedMass.Flow

/-! The two scalar margins in the high-zoom marked contradiction are
the manuscript's large-deviation and response coefficients. -/

noncomputable section
namespace FixedMass

theorem responseFlow_pos_le_terminal {strength t : ℝ} (hstrength : 0 < strength)
    (hcrit : strength < lambdaCritical) (ht : t ≤ 1) :
    0 < responseFlow strength t ∧ responseFlow strength t ≤ responseFlow strength 1 := by
  have h₀ := flowDenominator_pos hstrength hcrit ht
  have h₁ := flowDenominator_pos hstrength hcrit (t := 1) le_rfl
  have hCoeff : 0 ≤ strength^2/lambdaCritical^2 := by positivity
  have hDen : flowDenominator strength 1 ≤ flowDenominator strength t :=
    sub_le_sub_left (mul_le_mul_of_nonneg_left ht hCoeff) 1
  refine ⟨Real.rpow_pos_of_pos h₀ _,?_⟩
  unfold responseFlow
  rw [show (-1/4:ℝ) = -(1/4:ℝ) by ring,Real.rpow_neg h₀.le,Real.rpow_neg h₁.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos h₁ _) (Real.rpow_le_rpow h₁.le hDen (by norm_num))

theorem sqrt_marked_activation_cost {strength ν t : ℝ} (hstrength : 0 < strength)
    (hcrit : strength < lambdaCritical) (hν : ν ≤ 1) (ht : t ≤ 1) :
    Real.sqrt (2*ldBudget strength ν t*varianceFlow strength t) =
      Real.sqrt (1-ν)*Real.sqrt sobolevSq := by
  have hV : 0 < varianceFlow strength t :=
    div_pos (sq_pos_of_pos hstrength) (flowDenominator_pos hstrength hcrit ht)
  have hEq : 2*ldBudget strength ν t*varianceFlow strength t = (1-ν)*sobolevSq := by
    unfold ldBudget
    field_simp [hV.ne'] <;> ring
  rw [hEq,Real.sqrt_mul (sub_nonneg.mpr hν)]

theorem marked_activation_margins {strength ν t : ℝ} (hstrength : 0 < strength)
    (hcrit : strength < lambdaCritical) (hν : 0 < ν) (hν' : ν ≤ 1) (ht : t ≤ 1) :
    let κ := 1-Real.sqrt (1-ν)
    let Jstar := responseFlow strength 1
    0 < κ ∧ κ ≤ 1 ∧ 1 ≤ Jstar ∧
      Real.sqrt (2*ldBudget strength ν t*varianceFlow strength t) = (1-κ)*Real.sqrt sobolevSq ∧
      0 < responseFlow strength t ∧ responseFlow strength t ≤ Jstar := by
  intro κ Jstar
  have hκ : 0 < κ := sub_pos.mpr (by
    have h := Real.sqrt_lt_sqrt (sub_nonneg.mpr hν')
      (show 1-ν < 1 by linarith only [hν])
    simpa only [Real.sqrt_one] using h)
  have hJ : 1 ≤ Jstar := by
    simpa only [responseFlow_initial] using
      (responseFlow_pos_le_terminal hstrength hcrit (t := 0) zero_le_one).2
  have hEq : 1-κ = Real.sqrt (1-ν) := by dsimp only [κ]; ring
  refine ⟨hκ,sub_le_self _ (Real.sqrt_nonneg _),hJ,?_,responseFlow_pos_le_terminal hstrength hcrit ht⟩
  rw [hEq,sqrt_marked_activation_cost hstrength hcrit hν' ht]

end FixedMass
