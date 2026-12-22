import PaperAlignment.PowerSmallTail
import Critical.TransitArcGreenFee

noncomputable section
namespace Critical.Shield.Method.Cloud
open MeasureTheory Filter Set Topology Critical.Tangent.Even
open scoped ENNReal
set_option maxHeartbeats 450000
theorem polynomial_product (N Q:ℝ) :
    ∀ᶠ A in atTop, ∀ {Ω:Type} [m₀:MeasurableSpace Ω] {μ:Measure Ω}
      [IsProbabilityMeasure μ] {m:MeasurableSpace Ω} {E : Set Ω},
      m ≤ m₀ → MeasurableSet[m₀] E →
      (∀ F, MeasurableSet[m] F →
        μ.real (E ∩ F) ≤ Real.exp (-greenRate ⌈N⌉₊ A*A)/4*μ.real F + Real.exp (-(max 0 Q + 2)*A)) →
      @SmallConclusion Ω m₀ μ m E A N Q := by
  filter_upwards [eventual_half zero_lt_one N,eventually_ge_atTop (1:ℝ)]
    with A he h₀ Ω m₀ μ hμ m E hm hE h
  letI : MeasurableSpace Ω := m₀
  have ha := zero_lt_one.trans_le h₀
  have hs : Real.exp (-greenRate ⌈N⌉₊ A*A)/4 ≤ A^(-N)/2 := by
    have hu : N ≤ 128*((⌈N⌉₊+36:ℕ):ℝ) := by
      push_cast
      linarith only [Nat.le_ceil N, (Nat.cast_nonneg ⌈N⌉₊ : (0:ℝ) ≤ _)]
    have hb : Real.exp (-greenRate ⌈N⌉₊ A*A) ≤ A^(-N) := by
      rw [Real.rpow_def_of_pos ha,Real.exp_le_exp,neg_mul,greenRate,div_mul_cancel₀ _ ha.ne']
      linarith only [mul_le_mul_of_nonneg_right hu (Real.log_nonneg h₀)]
    linarith only [hb, Real.exp_pos (-greenRate ⌈N⌉₊ A*A)]
  have hd : Real.exp (-(max 0 Q+2)*A) ≤ A^(-N)/2 * Real.exp (-Q*A) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le)
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith only [ha,mul_le_mul_of_nonneg_right (le_max_right 0 Q) ha.le]
  let F := {x | A^(-N) < (μ[E.indicator (fun _ => (1:ℝ))|m]) x}
  have hf : μ.real F ≤ Real.exp (-Q*A) := by
    obtain ⟨hF,h₁⟩ := Alarm.OffBall.conditional (μ:=μ) (a:=A^(-N)) hm hE
    rw [inter_comm] at h₁
    have hh := h₁.trans ((h F hF).trans (add_le_add
      (mul_le_mul_of_nonneg_right hs measureReal_nonneg) hd))
    apply le_of_mul_le_mul_left _ (show 0 < A^(-N)/2 by positivity)
    linarith only [hh]
  refine ⟨hf,?_⟩
  intro p hp hpt Z hZ hz
  have hh := conditional_product hm hE (show 0 ≤ A^(-N) by positivity) hf
    (le_trans (by norm_num : (1:ℝ≥0∞) ≤ 2) hp) hpt hZ hz
  rw [div_eq_mul_inv, Real.rpow_mul ha.le, div_eq_mul_inv, Real.exp_mul]
  exact hh

end Critical.Shield.Method.Cloud
