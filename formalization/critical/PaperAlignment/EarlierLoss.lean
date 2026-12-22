import Critical.SpatialRestartShortLoss

/-! Any target exponent in the discarded heat legs and in the
rescaled local majorant, keeping the same polynomial cost. -/
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Board
open Filter
set_option maxHeartbeats 720000

theorem pulse_rates (n : ℕ) {κ γ : ℝ} (hκ : 0 < κ) (hγ : 0 < γ) (L h K₂ : ℝ) :
    ∀ᶠ A in atTop, ∀ {t b x : ℝ}, t = x^2 → t ≤ 1 → Real.exp (-(2*A)) ≤ b →
      t/b ≤ A^n →
      let w := pulsePrice t b L A κ
      let v := (2*(A^2*(A^2*x)))^4
      let E := Real.exp ((h+41)*A)
      w*(2*A^25+5)^4*v ≤ A^(n*5+123) ∧ A^(n*5+123) ≤ Real.exp A ∧
        w*(v*(Real.exp (-(K₂+40)*A)+4*E*Real.exp (-((h+K₂+90)*A)))+
          Real.exp (-(2*κ/3)*A^2)*E)+pulseLoss t b L A γ*E ≤ Real.exp (-(K₂+38)*A) := by
  filter_upwards [pulse_prices n hκ hγ L (h+K₂)] with A hc t b x ht hu hb hr w v E
  obtain ⟨hl,hh,he⟩ := hc ht hu hb hr
  refine ⟨hl,hh,?_⟩
  apply le_of_mul_le_mul_right _ (Real.exp_pos (K₂*A))
  have hs : Real.exp (-(K₂+40)*A) * Real.exp (K₂*A) = Real.exp (-40*A) := by
    rw [←Real.exp_add]; congr 1;ring
  have hs' : Real.exp (-(K₂+38)*A) * Real.exp (K₂*A) = Real.exp (-38*A) := by
    rw [←Real.exp_add]; congr 1;ring
  have hE : E * Real.exp (K₂*A) = Real.exp ((h+K₂+41)*A) := by
    unfold E;rw [←Real.exp_add]; congr 1;ring
  rw [hs']
  refine le_trans (le_of_eq ?_) he
  rw [←hE,←hs]
  unfold w v
  ring

#print axioms pulse_rates
end Critical.Shield.Method.Vary.Gauge.Board