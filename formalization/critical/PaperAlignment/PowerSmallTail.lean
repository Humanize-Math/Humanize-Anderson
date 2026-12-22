import PaperAlignment.PowerSmall
import Critical.JointOffLocal

/-! Conditional event and product conclusions at manuscript scale, for all finite real p. -/
noncomputable section
namespace Critical.Shield.Method.Cloud
open MeasureTheory Filter Set Topology
open scoped ENNReal
set_option maxHeartbeats 450000

def SmallConclusion {Ω : Type} [m₀ : MeasurableSpace Ω] (μ : Measure Ω)
    (m : MeasurableSpace Ω) (E : Set Ω) (A N Q:ℝ) : Prop :=
  μ.real {x | A^(-N) < (μ[E.indicator (fun _ => (1:ℝ))|m]) x} ≤ Real.exp (-Q*A) ∧
  ∀ (p:ℝ≥0∞), 2 ≤ p → p ≠ ∞ → ∀ Z : Ω→ℝ, StronglyMeasurable[m] Z → MemLp Z p μ →
    eLpNorm (E.indicator Z) p μ ≤
      ENNReal.ofReal (A ^ (-N/p.toReal)) * eLpNorm Z p μ +
      ENNReal.ofReal (Real.exp (-Q*A/(2*p.toReal))) * eLpNorm Z (2*p) μ

theorem eventual_half {κ:ℝ} (hκ:0<κ) (N:ℝ) :
    ∀ᶠ A in atTop, Real.exp (-κ*A) ≤ A^(-N) / 2 := by
  filter_upwards [(tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero N κ hκ).eventually
    (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2)),eventually_gt_atTop (0:ℝ)] with A he ha
  rw [Real.rpow_neg ha.le,← one_div,div_div,le_div_iff₀ (by positivity)]
  linarith

theorem eventual_product {κ:ℝ} (hκ:0<κ) (N Q:ℝ) :
    ∀ᶠ A in atTop, ∀ {Ω:Type} [m₀:MeasurableSpace Ω] {μ:Measure Ω}
      [IsProbabilityMeasure μ] {m:MeasurableSpace Ω} {E : Set Ω},
      m ≤ m₀ → MeasurableSet[m₀] E →
      (∀ F, MeasurableSet[m] F →
        μ.real (E ∩ F) ≤ Real.exp (-κ*A)*μ.real F + Real.exp (-(max 0 Q + 2)*A)) →
      @SmallConclusion Ω m₀ μ m E A N Q := by
  filter_upwards [eventual_half hκ N,eventual_half zero_lt_one N,eventually_gt_atTop (0:ℝ)]
    with A hs he ha Ω m₀ μ hμ m E hm hE h
  letI : MeasurableSpace Ω := m₀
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
