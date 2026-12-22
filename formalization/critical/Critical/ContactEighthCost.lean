import Critical.ContactEighthClock
import FixedMass.PhysicalSmallThresholdClocks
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

theorem threshold_tail (hf : 0 < f) (ha : 0 < a) :
    ∀ᶠ L : ℝ in atTop, let z := roughThreshold f L 4; Real.exp (-(a*L*z^2)) ≤ z^58 := by
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (29/(a*f^2)),
    eventually_ge_atTop (1:ℝ),eventually_roughThreshold_large_deviation_scale hf
      (by decide : 1 ≤ (4:ℕ))] with L hl hL hu
  let z := roughThreshold f L 4
  have hw : 0 < L := zero_lt_one.trans_le hL
  have hz : 0 ≤ Real.log L := Real.log_nonneg hL
  have ht := (div_le_iff₀' (by positivity)).mp hl
  have h₀ : (Real.log L)^2 ≤ (1+Real.log L)^8 :=
    (pow_le_pow_left₀ hz (le_add_of_nonneg_left zero_le_one) 2).trans
      (pow_le_pow_right₀ (le_add_of_nonneg_right hz) (by decide))
  have he : L*z^2 = f^2*(1+Real.log L)^8 :=
    finalRoughThreshold_normalization (strength := f) hw 4
  have hh : 29*Real.log L ≤ a*L*z^2 := by
    rw [mul_assoc a,he,← mul_assoc]
    exact (mul_le_mul_of_nonneg_right ht hz).trans (by
      rw [mul_assoc (a*f^2),← sq]; exact mul_le_mul_of_nonneg_left h₀ (by positivity))
  change Real.exp (-(a*L*z^2)) ≤ z^58
  refine (Real.exp_le_exp.mpr (neg_le_neg hh)).trans ?_
  have hs : L⁻¹ ≤ z^2 := (inv_le_iff_one_le_mul₀ hw).mpr (by rw [mul_comm]; exact hu (le_refl z))
  rw [Real.exp_neg,show (29:ℝ) = ((29:ℕ):ℝ) by norm_num,
    Real.exp_nat_mul,Real.exp_log hw,← inv_pow]
  exact (pow_le_pow_left₀ (by positivity) hs 29).trans_eq (by rw [← pow_mul])

variable {C : ℝ}

theorem threshold_moment (hf : 0 < f) (ha : 0 < a) (hc : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop, ∀ {g : ℝ}, 0 < g → 1 ≤ Real.sqrt L*g →
    let z := roughThreshold f L 4
    ((1+C)*z)^58 + Real.exp (-(a*L*z^2))*C^58 ≤ (Stay.Source.factor g*g/4)^58 := by
  filter_upwards [threshold_tail hf ha,threshold_absorb f (8*(1+C)),
    eventually_ge_atTop (1:ℝ)] with L ht he hL
  intro g hg hs z
  have hz : 0 < z := threshold hf hL
  let u := (1+C)*z
  have hu : 0 ≤ u := by unfold u; positivity
  have hv : Real.exp (-(a*L*z^2))*C^58 ≤ u^58 := by
    apply (mul_le_mul_of_nonneg_right ht (pow_nonneg hc 58)).trans
    rw [← mul_pow,mul_comm z C]
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hz.le) _
  have hx : 2*u ≤ Stay.Source.factor g*g/4 := by
    have hh : 8*(1+C)*z ≤ Stay.Source.factor g*g := he hg hs
    unfold u
    linarith only [hh]
  refine (add_le_add le_rfl hv).trans (le_trans ?_ (pow_le_pow_left₀
    (by positivity : 0 ≤ 2*u) hx 58))
  rw [mul_pow 2 u,← two_mul]
  exact mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ) ≤ 2^58) (pow_nonneg hu 58)

end Critical.Shield.Alarm.OffBall.Source
