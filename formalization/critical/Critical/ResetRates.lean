import Critical.ResetCost

/-! Scale separation at the integer change of schedule. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 420000
local notation "ν" => (volume : Measure UnitTorus)

variable {β : ℝ}

theorem eventually_poly {c : ℝ} (hc : 0 < c) (k : ℕ) (C : ℝ) :
    ∀ᶠ M : ℝ in atTop, C*M^k ≤ Real.exp (c*M) := by
  have hh := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k:ℝ) c hc).const_mul C
  rw [mul_zero] at hh
  filter_upwards [hh.eventually (gt_mem_nhds zero_lt_one)] with M hM
  change C*(M^(k:ℝ)*Real.exp (-c*M)) < 1 at hM
  rw [Real.rpow_natCast,← mul_assoc,neg_mul,Real.exp_neg,← div_eq_mul_inv,
    div_lt_one (Real.exp_pos _)] at hM
  exact hM.le

theorem rms_charge (hβ : 0 < β) (C : ℝ) :
    ∀ᶠ M : ℝ in atTop, ∀ {t : ℝ}, β*M/2 ≤ depth t →
      (C*M^4 + 25^4*Real.exp (β*M/200))^2 ≤ threshold t := by
  filter_upwards [eventually_poly (show 0 < β/12 by positivity) 4 (2*|C|),
      eventually_poly (show 0 < β/12 - β/200 by linarith only [hβ]) 0 (2*25^4)]
    with M hC hA
  intro t ht
  rw [pow_zero,mul_one,sub_mul,Real.exp_sub,le_div_iff₀ (Real.exp_pos _)] at hA
  have h : |C*M^4 + 25^4*Real.exp (β*M/200)| ≤ Real.exp (β/12*M) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ M^4),abs_of_nonneg (by positivity : 0 ≤ (25:ℝ)^4*Real.exp (β*M/200))]
    rw [show β/200*M = β*M/200 by ring] at hA
    linarith only [hA,hC]
  rw [← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) h 2).trans ?_
  rw [threshold,← Real.exp_nat_mul,Real.exp_le_exp]
  push_cast
  linarith only [ht]

theorem total_charge (hβ : 0 < β) (K C : ℝ) :
    ∀ᶠ M : ℝ in atTop, K*M*loss β M C ≤ Real.exp (-(β*M)/60) := by
  filter_upwards [eventually_poly (show 0 < β/60 by positivity) 1 (K*(4+C^2))]
    with M h
  rw [pow_one] at h
  rw [loss,show K*M*((4+C^2)*Real.exp (-(β*M)/30)) =
    K*(4+C^2)*M*Real.exp (-(β*M)/30) by ring]
  exact (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans_eq
    (by rw [← Real.exp_add]; congr 1; ring)

end Critical.Shield.Reset
