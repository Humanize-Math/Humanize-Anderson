import Critical.ContactBridgeInterpolation
import Critical.JointOffRoughGrid
import Critical.AlarmMassCosts

/-! The logarithmic loss at the roughness threshold fits inside
the small power allowed by the single-slot test. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source
open PAM4D FixedMass MeasureTheory Filter Topology
set_option maxHeartbeats 470000
set_option maxRecDepth 2300

variable {f D a L g : ℝ}

theorem threshold_clock (f D : ℝ) :
    ∀ᶠ L : ℝ in atTop, (D*roughThreshold f L 4*Real.sqrt L)^128 ≤ Real.sqrt L := by
  let K := (D*f)^128*2^512
  filter_upwards [(Mass.rate_zero K 512).eventually (ge_mem_nhds zero_lt_one),
    Real.tendsto_log_atTop.eventually_ge_atTop 1,eventually_gt_atTop (0:ℝ)] with L hb hl hL
  have hw := Real.sqrt_pos.mpr hL
  have he : D*roughThreshold f L 4*Real.sqrt L = D*f*(1+Real.log L)^4 := by
    rw [roughThreshold,show -(1:ℝ)/2 = -(1/2:ℝ) by ring,Real.rpow_neg hL.le,
      ← Real.sqrt_eq_rpow]
    field_simp
    ring
  rw [Mass.rate,← Real.sqrt_eq_rpow,← mul_div_assoc,div_le_iff₀ hw,one_mul] at hb
  rw [he,mul_pow,← pow_mul]
  have hu := pow_le_pow_left₀ (by linarith only [hl] : 0 ≤ 1+Real.log L)
    (show 1+Real.log L ≤ 2*Real.log L by linarith only [hl]) 512
  rw [mul_pow] at hu
  exact (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (D*f)^128)).trans
    (by rw [← mul_assoc]; exact hb)

theorem threshold_absorb (f D : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ {g : ℝ}, 0 < g → 1 ≤ Real.sqrt L*g →
      D*roughThreshold f L 4 ≤ Stay.Source.factor g*g := by
  filter_upwards [threshold_clock f D,eventually_gt_atTop (0:ℝ)] with L he hL
  intro g hg hs
  have hw := Real.sqrt_pos.mpr hL
  have hp : 0 < Stay.Source.factor g := by unfold Stay.Source.factor; positivity
  apply le_of_pow_le_pow_left₀ (by decide : (128:ℕ) ≠ 0) (by positivity)
  have ht := one_le_pow₀ (n := 127) hs
  rw [mul_pow] at ht
  rw [mul_pow (D * roughThreshold f L 4)] at he
  apply le_of_mul_le_mul_right _ (pow_pos hw 128)
  refine he.trans ?_
  rw [mul_pow (Stay.Source.factor g),show g^128 = g*g^127 by rw [← pow_succ'],
    ← mul_assoc,Stay.Source.factor_cancel hg,one_mul,
    show (Real.sqrt L)^128 = (Real.sqrt L)^127*Real.sqrt L by rw [← pow_succ],
    ← mul_assoc,mul_comm (g^127)]
  exact le_mul_of_one_le_left hw.le ht

end Critical.Shield.Alarm.OffBall.Source
