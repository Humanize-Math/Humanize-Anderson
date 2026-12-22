import Critical.ResetRates

/-! Polynomial heat constants are absorbed by the available exponential
margin, including on the exceptional set. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance alarmBridgePriceInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 270000
local notation "ν₀" => (volume : Measure UnitTorus)

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
    {t n β N τ C D A H : ℝ}

def fourthFee (β N : ℝ) := Real.exp ((β/8)*N)

theorem fourth_budget (hb : 0 < β) (hD : 0 ≤ D) (C : ℝ) :
    ∀ᶠ N in atTop, ∀ {t n : ℝ}, 0 < n → n ≤ N → Real.exp (-3*N) ≤ t →
      (D*n^4+25^4*Real.exp (β*N/200))^2*C^2 +
        miss N * (((D*n^4+25^4*C^2)/t)^2*C^2) ≤ (fourthFee β N)^2 := by
  have hp : 0 < β/16 := by positivity
  filter_upwards [eventually_poly hp 4 (2*D),
    eventually_poly (show 0 < β/16-β/200 by linarith only [hb]) 0 (2*25^4),
    eventually_poly hp 0 (2*25^4*C^2),
    eventually_poly (show 0 < β/8 by positivity) 0 (2*C^2)] with N h₁ h₂ h₃ h₄
  intro t n hn hN ht
  have hu := hn.trans_le hN
  have hm := Real.exp_pos (β/16*N)
  have he := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn.le hN 4) hD
  rw [pow_zero,mul_one,sub_mul,Real.exp_sub,le_div_iff₀ (Real.exp_pos _),
    show β/200*N = β*N/200 by ring] at h₂
  rw [pow_zero,mul_one] at h₃ h₄
  have hgood : D*n^4+25^4*Real.exp (β*N/200) ≤ Real.exp (β/16*N) := by
    linarith only [he,h₁,h₂]
  have hbad : D*n^4+25^4*C^2 ≤ Real.exp (β/16*N) := by
    linarith only [he,h₁,h₃]
  have hm' : miss N ≤ t^2 := by
    refine le_trans ?_ (pow_le_pow_left₀ (Real.exp_pos _).le ht 2)
    rw [miss,sq,← Real.exp_add,Real.exp_le_exp]
    linarith only [hu]
  have ht' := (Real.exp_pos _).trans_le ht
  refine (add_le_add (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) hgood 2) (sq_nonneg _))
    (mul_le_mul_of_nonneg_right hm' (by positivity : 0 ≤ ((D*n^4+25^4*C^2)/t)^2*C^2))).trans ?_
  rw [div_pow,← mul_assoc (t^2),mul_div_cancel₀ _ (sq_pos_of_pos ht').ne']
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) hbad 2) (sq_nonneg _))).trans ?_
  rw [← two_mul,show Real.exp (β/16*N)^2 = fourthFee β N by
    rw [fourthFee,sq,← Real.exp_add]; congr 1; ring]
  exact (le_of_eq (by ring : 2*(fourthFee β N*C^2) = fourthFee β N*(2*C^2))).trans
    ((mul_le_mul_of_nonneg_left h₄ (Real.exp_pos _).le).trans_eq (sq _).symm)

end Critical.Shield.Reset

