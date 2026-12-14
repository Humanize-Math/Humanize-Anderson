import FixedMass.PhysicalRoughJumpLocalTail
import FixedMass.TerminalGoodEvent

/-! Absorb the local jump exception using the strict rate available
on the preceding interval and the uniform rough threshold. -/

open Filter MeasureTheory Set
open scoped ENNReal FixedMass Topology

noncomputable section
namespace FixedMass

theorem eventually_physicalRough_jump_strict_of_rate_margin
    {strength before rate c z₁ : ℝ} (hStrength : 0 < strength)
    (hRate : 0 ≤ rate) (hBefore : rate < before) (hRare : rate*z₁^2 < c/2)
    {k : ℕ} (hk : 1 ≤ k) :
    ∀ᶠ L : ℝ in atTop, ∀ {z : ℝ}, z ∈ Icc (roughThreshold strength L k) z₁ →
      Real.exp (-(before*L*z^2))+Real.exp (-(c/2*L)) < Real.exp (-(rate*L*z^2)) := by
  let d := before-rate
  have hd : 0 < d := sub_pos.mpr hBefore
  have hLim := finalRoughTail_superpolynomial hd hStrength hk 0
  have hHalf : ∀ᶠ L : ℝ in atTop, Real.exp (-(d*L*roughThreshold strength L k^2)) < 1/2 := by
    filter_upwards [hLim.eventually_lt_const (show (0:ℝ) < 1/2 by norm_num),
      eventually_ge_atTop (1:ℝ)] with L hSmall hL
    have hF : 0 < finalRadius L := Real.rpow_pos_of_pos (zero_lt_one.trans_le hL) _
    have hF₁ : finalRadius L ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL (by norm_num)
    have hInv : 1 ≤ (finalRadius L)⁻¹^4 := one_le_pow₀ (by
      simpa only [one_div] using (one_le_div hF).2 hF₁)
    exact (le_mul_of_one_le_left (Real.exp_nonneg _) hInv).trans_lt (by
      simpa only [Real.rpow_zero,one_mul] using hSmall)
  let e := c/2-rate*z₁^2
  have he : 0 < e := sub_pos.mpr hRare
  have hExc : Tendsto (fun L : ℝ ↦ Real.exp (-(e*L))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop he))
  filter_upwards [hHalf,hExc.eventually_lt_const (show (0:ℝ) < 1/2 by norm_num),
    eventually_ge_atTop (1:ℝ)] with L hOne hTwo hL z hz
  have hζ : 0 ≤ roughThreshold strength L k := by
    unfold roughThreshold
    exact mul_nonneg (mul_nonneg hStrength.le (Real.rpow_nonneg (zero_le_one.trans hL) _))
      (pow_nonneg (add_nonneg zero_le_one (Real.log_nonneg hL)) _)
  have hz₀ := hζ.trans hz.1
  have hSmall₁ : Real.exp (-(d*L*z^2)) < 1/2 :=
    (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hζ hz.1 2)
      (mul_nonneg hd.le (zero_le_one.trans hL))))).trans_lt hOne
  have hDiff : e ≤ c/2-rate*z^2 := by
    dsimp only [e]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz₀ hz.2 2) hRate) _
  have hSmall₂ : Real.exp (-((c/2-rate*z^2)*L)) < 1/2 :=
    (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hDiff (zero_le_one.trans hL)))).trans_lt hTwo
  calc
    _ = (Real.exp (-(d*L*z^2))+Real.exp (-((c/2-rate*z^2)*L)))*Real.exp (-(rate*L*z^2)) := by
      rw [add_mul,← Real.exp_add,← Real.exp_add]
      congr 2 <;> dsimp only [d] <;> ring
    _ < 1*Real.exp (-(rate*L*z^2)) :=
      mul_lt_mul_of_pos_right (by linarith only [hSmall₁,hSmall₂]) (Real.exp_pos _)
    _ = _ := one_mul _

end FixedMass
