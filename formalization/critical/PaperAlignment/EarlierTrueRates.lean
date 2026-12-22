import PaperAlignment.EarlierLoss

/-! Absorb the polynomial shell losses in the prescribed exponential remainder. -/
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Board
open Filter
set_option maxHeartbeats 720000


theorem true_rates (n : ℕ) {κ γ : ℝ} (hκ : 0 < κ) (hγ : 0 < γ) (L h K₂ : ℝ) :
    ∀ᶠ A in atTop, ∀ {t b x : ℝ}, t = x^2 → t ≤ 1 → Real.exp (-(2*A)) ≤ b →
      t/b ≤ A^n →
      let w := pulsePrice t b (L*A^2) A κ
      let v := (2*(A^2*(A^2*x)))^4
      let E := Real.exp ((h+41)*A)
      w*(2*A^25+5)^4*v ≤ A^(n*5+127) ∧
        pulseLoss t b (L*A^2) A γ*E ≤ Real.exp (-K₂*A) := by
  filter_upwards [pulse_rates n hκ hγ L h K₂,eventually_ge_atTop (1:ℝ)] with A hc ha t b x ht hu hb hr w v E
  obtain ⟨hl,_,he⟩ := hc ht hu hb hr
  have ha' : 0 < A := zero_lt_one.trans_le ha
  have hs : 0 < b := (Real.exp_pos _).trans_le hb
  have ht' : 0 ≤ t := (sq_nonneg _).trans_eq ht.symm
  have hh : 0 ≤ pulsePrice t b L A κ := by unfold pulsePrice; positivity
  have h₀ : A^4 ≤ Real.exp (4*A) := by
    have hh : A ≤ Real.exp A := by linarith only [Real.add_one_le_exp A]
    rw [show (4:ℝ)*A = (↑(4:ℕ):ℝ)*A by norm_num,Real.exp_nat_mul]
    exact pow_le_pow_left₀ ha'.le hh 4
  constructor
  · rw [show n*5+127 = 4+(n*5+123) by omega,pow_add]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hl (by positivity))
    unfold w v pulsePrice
    ring
  have hyp : pulseLoss t b L A γ*E ≤ Real.exp (-(K₂+38)*A) :=
    (le_add_of_nonneg_left (by positivity)).trans he
  refine le_trans (le_of_eq ?_) ((mul_le_mul h₀ hyp (by unfold pulseLoss E; positivity)
    (Real.exp_pos _).le).trans ?_)
  · unfold pulseLoss
    ring
  rw [←Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith only [ha'])

#print axioms true_rates
end Critical.Shield.Method.Vary.Gauge.Board