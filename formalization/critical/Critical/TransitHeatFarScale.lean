import Critical.TransitHeatFarRate
import Critical.TransitHeatFarActivation

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitHeatFarScaleInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


open Shot
namespace Room

theorem sharp_window (q : Plan β) (d : ℕ) :
    ∀ᶠ A in atTop, ∀ {j : ℕ}, (j:ℝ) ≤ q.setup.loss.K*A →
      ∀ {y : ℝ}, y ≤ -β*A/2 →
      2*((j:ℝ)*((2*(A^(d+2)+2)+1)^4*Real.exp ((12/5)*y))) ≤ Real.exp ((9/4)*y) := by
  filter_upwards [polynomial_margin (2*q.setup.loss.K*7^4) (1+(d+2)*4)
    (show -(3*β/40) < 0 by linarith only [q.beta]),eventually_ge_atTop (1:ℝ)] with A hp ha j hj y hy
  rw [neg_zero,zero_mul,Real.exp_zero,mul_one,neg_neg] at hp
  have ha₀ := zero_lt_one.trans_le ha
  have hl := q.setup.loss.pos
  have ht := one_le_pow₀ (n:=d+2) ha
  have hb : (2*(A^(d+2)+2)+1)^4 ≤ (7*A^(d+2))^4 :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  have h₁ := mul_le_mul_of_nonneg_right hp (Real.exp_pos ((12/5)*y)).le
  rw [← Real.exp_add] at h₁
  refine (mul_le_mul_of_nonneg_left (mul_le_mul hj
    (mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le) (by positivity)
    (by positivity)) (by norm_num : (0:ℝ) ≤ 2)).trans (le_trans ?_
      (h₁.trans (Real.exp_le_exp.mpr (by linarith only [hy]))))
  rw [pow_add A 1,pow_one,pow_mul]
  exact le_of_eq (by ring)

theorem stripe_loss (n p : ℕ) (hb : 0 < β) :
    ∀ᶠ A : ℝ in atTop, ∀ {y : ℝ}, y ≤ -β*A/2 →
      nearLoss n p A * Real.exp ((9/4)*y)^(15/16:ℝ) *
        (4*(3*A^2*Real.sqrt (Real.exp (2*y))))^4 / Real.exp (2*y)^3 ≤ Real.exp (y/16) := by
  filter_upwards [polynomial_margin (12^4*8*(n:ℝ)) (p+8)
    (show -(3*β/128) < 0 by linarith)] with A hp y hy
  rw [neg_zero,zero_mul,Real.exp_zero,mul_one,neg_neg] at hp
  have h₁ := mul_le_mul_of_nonneg_right hp (Real.exp_pos ((7/64)*y)).le
  rw [← Real.exp_add] at h₁
  refine le_trans (le_of_eq ?_) (h₁.trans (Real.exp_le_exp.mpr (by linarith only [hy])))
  rw [← Real.exp_mul,Real.sqrt_eq_rpow,← Real.exp_mul,nearLoss,pow_add]
  have h₂ : Real.exp ((9/4*y)*(15/16)) * Real.exp ((2*y)*(1/2))^4 / Real.exp (2*y)^3 =
      Real.exp ((7/64)*y) := by
    rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add,← Real.exp_sub]
    congr 1
    push_cast
    ring
  rw [← h₂]
  ring

end Room

end Gauge
end Critical.Shield.Method.Vary
