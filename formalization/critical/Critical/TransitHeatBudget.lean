import Critical.TransitHeatLift

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitHeatBudgetInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge.Shot
namespace Backheat
open Finset


/-- Linear reconstruction order suffices. The polynomial coefficient loss only acts on
errors that are Gaussian in the large length parameter. -/
theorem squeeze {c H K : ℝ} (hc : 0 < c) (hH : 0 ≤ H) (hK : 0 ≤ K) :
    ∀ᶠ A : ℝ in atTop, ∃ n : ℕ, 0 < n ∧
      ∀ {τ R M E J : ℝ}, c*A^2 ≤ R^2/(32*τ) →
      M ≤ Real.exp (H*A) → E ≤ Real.exp (-c*A^2) → J ≤ Real.exp (-c*A^2) →
      total τ R n M E J ≤ Real.exp (-K*A) := by
  let r := 8*(K+H+16)
  have hr : 0 < r := by unfold r; positivity
  filter_upwards [eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop ((K+H+8*r+24)/c)] with A hA ha
  have ha₀ : 0 < A := by linarith
  have hb : (K+H+8*r+24)*A ≤ c*A^2 := by
    have := mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp ha) ha₀.le
    linarith
  let n := ⌈r*A⌉₊
  have hn : r*A ≤ n := Nat.le_ceil _
  have hn' : (n:ℝ) < r*A+1 := Nat.ceil_lt_add_one (by positivity)
  have hn₀ : 0 < (n:ℝ) := lt_of_lt_of_le (by positivity) hn
  refine ⟨n,by exact_mod_cast hn₀,?_⟩
  intro τ R M E J hR hM hE hJ
  let a := Real.exp (-c*A^2)
  let b := Real.exp (H*A)
  let u := Real.exp (-K*A-16)
  have h₀ : 0 < a := Real.exp_pos _
  have h₁ : 0 < b := Real.exp_pos _
  have h₂ : 0 < u := Real.exp_pos _
  have hB : 1 ≤ b := Real.one_le_exp_iff.mpr (by positivity)
  have hab : a ≤ b := (Real.exp_le_one_iff.mpr (by
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith : -c ≤ 0) (sq_nonneg _))).trans hB
  have hod : (7/8:ℝ)^n*b ≤ u := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 7/8)
      (show (7/8:ℝ) ≤ Real.exp (-(1/8:ℝ)) by linarith [Real.add_one_le_exp (-(1/8:ℝ))]) n
    refine (mul_le_mul_of_nonneg_right h h₁.le).trans ?_
    unfold u b
    rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
    unfold r at hn
    linarith
  have hs : (9:ℝ)^n*(a*b) ≤ u := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 9)
      (show (9:ℝ) ≤ Real.exp 8 by linarith [Real.add_one_le_exp 8]) n
    refine (mul_le_mul_of_nonneg_right h (mul_nonneg h₀.le h₁.le)).trans ?_
    unfold u a b
    rw [← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
    linarith
  have hu : a ≤ a*b := le_mul_of_one_le_right h₀.le hB
  have hua : a ≤ u := hu.trans ((le_mul_of_one_le_left (by positivity)
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 9))).trans hs)
  have eh : heatLoss R τ ≤ 4*a := by
    unfold heatLoss a
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    rw [neg_div,neg_mul]
    exact neg_le_neg hR
  have he : E+(J+heatLoss R τ*(J+(E+M))) ≤ 14*(a*b) := by
    have h₃ : J+(E+M) ≤ 3*b := by linarith
    have h₄ : 0 ≤ heatLoss R τ := by unfold heatLoss; positivity
    have hl := (mul_le_mul_of_nonneg_left h₃ h₄).trans
      (mul_le_mul_of_nonneg_right eh (by positivity))
    linarith
  have hh := (mul_le_mul_of_nonneg_left hM (pow_nonneg (by norm_num : (0:ℝ) ≤ 7/8) n)).trans hod
  have hk := mul_le_mul_of_nonneg_left he (pow_nonneg (by norm_num : (0:ℝ) ≤ 9) n)
  have hem : 16*u ≤ Real.exp (-K*A) := by
    refine (mul_le_mul_of_nonneg_right
      (show (16:ℝ) ≤ Real.exp 16 by linarith [Real.add_one_le_exp 16]) h₂.le).trans_eq ?_
    unfold u
    rw [← Real.exp_add]
    ring_nf
  unfold total
  linarith

end Backheat
end Gauge.Shot
end Critical.Shield.Method.Vary
