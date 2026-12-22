import Critical.TransitFreezeBoxes
import Critical.AnnulusFrozenCost

noncomputable section
namespace Critical.Shield.Frozen
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set RealAxis
open scoped FixedMass InnerProductSpace ContinuousMap
local instance annulusFrozenSlackInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 270000

variable {Z : Type} [MeasurableSpace Z] {t w δ D ε : ℝ} {a b : HeatSymbol}

private theorem lower_half {x : ℝ} (h : x ≤ 1/2) : Real.smoothTransition x ≤ 1/2 := by
  rcases le_or_gt x 0 with hx|hx
  · rw [Real.smoothTransition.zero_of_nonpos hx]; norm_num
  have he : x ≤ 1-x := by linarith only [h]
  have hw : expNegInvGlue x ≤ expNegInvGlue (1-x) := by
    rw [expNegInvGlue,expNegInvGlue,if_neg (not_le_of_gt hx),
      if_neg (not_le_of_gt (hx.trans_le he)),Real.exp_le_exp,neg_le_neg_iff]
    exact inv_anti₀ hx he
  rw [Real.smoothTransition,div_le_iff₀ (Real.smoothTransition.pos_denom _)]
  linarith only [hw]

theorem spare (x : ℝ) : -1/8+1/64 ≤ j₀ x := by
  have hs : 0 ≤ Real.smoothTransition (2-16*x)*Real.smoothTransition (2+16*x) :=
    mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  have he : Real.smoothTransition (2-16*x)*Real.smoothTransition (2+16*x) ≤
      Real.smoothTransition (2+16*x) :=
    mul_le_of_le_one_left (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)
  rw [j₀,mul_assoc]
  rcases le_or_gt 0 x with hx|hx
  · linarith only [mul_nonneg hx hs]
  rcases le_or_gt x (-1/8) with hu|hu
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith only [hu] : 2+16*x ≤ 0)]
    norm_num
  rcases le_or_gt (-1/8+1/64) x with hl|hl
  · exact hl.trans (le_mul_of_le_one_right hx.le (he.trans (Real.smoothTransition.le_one _)))
  have hh := he.trans (lower_half (by linarith only [hl]))
  linarith only [mul_le_mul_of_nonpos_left hh hx.le,hu]

private theorem upper_step {x : ℝ} (h : 7/8 ≤ x) : 1 ≤ Real.smoothTransition x + 1/64 := by
  rcases le_or_gt 1 x with hx|hx
  · rw [Real.smoothTransition.one_of_one_le hx];norm_num
  have hp : 0 < x := lt_of_lt_of_le (by norm_num : (0:ℝ) < 7/8) h
  have hm := sub_pos.mpr hx
  have ha : 64 ≤ Real.exp 6 := by
    rw [show (6:ℝ) = (6:ℕ)*1 by norm_num,Real.exp_nat_mul]
    exact (by norm_num : (64:ℝ) ≤ (1+1)^6).trans
      (pow_le_pow_left₀ (by norm_num) (Real.add_one_le_exp _) _)
  have hb : 6 + -(1-x)⁻¹ ≤ -x⁻¹ := by
    have hu := inv_anti₀ (by norm_num : (0:ℝ)<7/8) h
    have hl := inv_anti₀ hm (by linarith only [h] : 1-x ≤ 1/8)
    linarith only [hu,hl]
  have hc : 64*expNegInvGlue (1-x) ≤ expNegInvGlue x := by
    rw [expNegInvGlue,expNegInvGlue,if_neg (not_le_of_gt hm),if_neg (not_le_of_gt hp)]
    exact (mul_le_mul_of_nonneg_right ha (Real.exp_pos _).le).trans
      ((Real.exp_add _ _).symm.le.trans (Real.exp_le_exp.mpr hb))
  rw [←sub_le_iff_le_add,Real.smoothTransition,le_div_iff₀ (Real.smoothTransition.pos_denom x)]
  linarith only [hc,expNegInvGlue.nonneg (1-x)]

theorem slack (hd : 0 < δ) (hu : δ ≤ 1/8) :
    Freeze.Tolerance δ (δ/2048) := by
  refine ⟨by positivity,by linarith only [hu],by linarith only [hd],1/64,by norm_num,spare,?_⟩
  intro x hx
  exact upper_step ((le_div_iff₀ hd).mpr (by linarith only [hx,hd]))

theorem shifted_slack (hd : 0 < δ) (hu : δ ≤ 1/8) :
    Freeze.Tolerance δ (δ/1024) := by
  refine ⟨by positivity,by linarith only [hu],by linarith only [hd],1/64,by norm_num,spare,?_⟩
  intro x hx
  exact upper_step ((le_div_iff₀ hd).mpr (by linarith only [hx]))

end Critical.Shield.Frozen

