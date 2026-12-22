import Critical.ContactSurveyEstimates
import Critical.AlarmScaleExponent
import Critical.AlarmScaleLower

/-! On the recorded corridor the two powers saved at first contact
pay the low-order tensor budget in the activation calculation. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Alarm.Mass Alarm.Mass.Force
open scoped FixedMass Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 370000

theorem corridor_tiny {i : Cutoff} {N : ℝ} (h : Record.Corridor N i) :
    coupling i.strength i.ε ≤ 2*Real.pi * tiny N^256 := by
  have hn := i.length_pos.trans_eq h.length
  have he : tiny N^256 = (Real.sqrt N)⁻¹ := by
    rw [tiny_pow hn,Real.sqrt_eq_rpow,← Real.rpow_neg hn.le]
    norm_num
  rw [he,← div_eq_mul_inv,← h.length]
  exact div_le_div_of_nonneg_right h.strength (Real.sqrt_nonneg _)

theorem low_quotas (R : ℝ) :
    ∀ᶠ N in atTop, ∀ {i}, Record.Corridor N i →
      (coupling i.strength i.ε)^(63/32:ℝ) ≤ budget N * small N^7 ∧
      R*(coupling i.strength i.ε)^2 ≤ budget N * small N^7 := by
  filter_upwards [tiny_margins ((2*Real.pi)^(63/32:ℝ)),tiny_margins (|R| * (2*Real.pi)^2),
    eventually_ge_atTop (1:ℝ)] with N h₁ h₂ hN
  intro i hi
  have hn := zero_lt_one.trans_le hN
  have ht := tiny_pos hn
  have hg : 0 < coupling i.strength i.ε := div_pos i.coupling_pos (Real.sqrt_pos.mpr i.length_pos)
  have pay {C : ℝ} {a : ℕ} (hc : 0 ≤ C) (ha : 497 ≤ a) (h : C*tiny N ≤ 1/2) :
      C*tiny N^a ≤ budget N * small N^7 := by
    rw [show (7:ℕ) = 4*1+3 from rfl,quota_eq hn]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht.le (tiny_small hN) ha) hc).trans ?_
    rw [show (497:ℕ) = 1+quota 1 from rfl,pow_add,pow_one,← mul_assoc]
    exact (mul_le_mul_of_nonneg_right h (pow_nonneg ht.le _)).trans_eq (by ring)
  constructor
  · refine (Real.rpow_le_rpow hg.le (corridor_tiny hi) (by norm_num : (0:ℝ) ≤ 63/32)).trans ?_
    rw [Real.mul_rpow (by positivity) (by positivity),← Real.rpow_natCast_mul ht.le,
      show ((256:ℕ):ℝ)*(63/32) = ((504:ℕ):ℝ) by norm_num,Real.rpow_natCast]
    exact pay (by positivity) (by decide) h₁
  · refine (mul_le_mul (le_abs_self R) (pow_le_pow_left₀ hg.le (corridor_tiny hi) 2)
      (sq_nonneg _) (abs_nonneg _)).trans ?_
    rw [mul_pow,← pow_mul,← mul_assoc]
    exact pay (by positivity) (by decide) h₂

end Critical.Shield.Method
