import Critical.AnnulusFrozenOrder

noncomputable section
namespace Critical.Shield.Frozen
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set RealAxis
open scoped FixedMass InnerProductSpace ContinuousMap
local instance annulusFrozenTrackInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 270000

variable {Z : Type} [MeasurableSpace Z] {t w δ D ε : ℝ} {a b : HeatSymbol}

variable {x y : ℝ}

private theorem decreasing (_ht : 0 < t) (hx : 0 < x) (hxy : x ≤ y) :
    cutoffGreenSymbol t y ≤ cutoffGreenSymbol t x := by
  have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (t*x))
    (Real.exp_pos (-t*x)).le
  rw [← Real.exp_add,neg_mul,add_neg_cancel,Real.exp_zero] at he
  have hf := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-t*y - -t*x))
    (Real.exp_pos (-t*x)).le
  rw [← Real.exp_add,sub_add_cancel] at hf
  rw [cutoffGreenSymbol,cutoffGreenSymbol,div_le_div_iff₀ (hx.trans_le hxy) hx,
    freeHeatSymbol,freeHeatSymbol]
  simp only [neg_mul] at hf ⊢
  linarith only [mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hxy),
    mul_le_mul_of_nonneg_left hf hx.le]

private theorem increasing (ht : 0 < t) (hx : 0 < x) (hxy : x ≤ y) :
    x + correctionSymbol t x ≤ y + correctionSymbol t y := by
  apply le_of_mul_le_mul_left _ (cutoffGreenSymbol_pos ht (hx.trans_le hxy))
  rw [cutoffGreenSymbol_mul_regularized ht (hx.trans_le hxy)]
  exact (mul_le_mul_of_nonneg_right (decreasing ht hx hxy)
    (add_nonneg hx.le (correctionSymbol_pos ht hx).le)).trans_eq
      (cutoffGreenSymbol_mul_regularized ht hx)


theorem corr_step (ht : 0 < t) (hx : 0 < x) (hy : 0 < y) :
    correctionSymbol t x - correctionSymbol t y ≤ |x-y| := by
  rcases le_total x y with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    linarith only [increasing ht hx h]
  exact (sub_nonpos.mpr (Screen.corr_antitone ht hy h)).trans (abs_nonneg _)

end Critical.Shield.Frozen

