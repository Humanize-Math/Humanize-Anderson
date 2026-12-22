import Critical.TransitArcJetPair

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body Collar
open scoped FixedMass NNReal InnerProductSpace ComplexConjugate ContDiff
local instance arcKineticFeeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 370000
local notation "State" => Trajectory.Body
local notation "H" => UnitTorusL2
local notation "D₀" => UnitTorusDomain

namespace Gauge
namespace JetCut

variable {A b γ C s σ : ℝ}

def tailPrice (A γ C σ : ℝ) :=
  40*(Real.exp A^22)^2*(Real.exp A^7*Real.exp (-(γ*A^2)))*(2*(Real.exp (C*A)*σ))

def TailBudget (A γ C b : ℝ) :=
  ∀ {s σ : ℝ}, 0 < s → s ≤ 1 → s⁻¹ ≤ Real.exp A^6 → 0 ≤ σ →
    tailPrice A γ C σ + tailPrice A γ C σ ≤ σ*Real.exp (-b*A)/s^3*s^20

theorem tail_budgets (hγ : 0 < γ) (C b : ℝ) : ∀ᶠ A in atTop, TailBudget A γ C b := by
  filter_upwards [eventually_ge_atTop (160:ℝ),
    eventually_ge_atTop ((172+C+b)/γ)] with A ha hu s σ hs ht hi hσ
  have he : 160 ≤ Real.exp A := by linarith only [ha,Real.add_one_le_exp A]
  have h₀ : Real.exp (-(120*A)) ≤ s^20 := by
    rw [Real.exp_neg,show Real.exp (120*A) = (Real.exp A^6)^20 by
      rw [←pow_mul,←Real.exp_nat_mul]; norm_num]
    have hx := pow_le_pow_left₀ (by positivity) hi 20
    rw [inv_pow] at hx
    simpa [one_div] using (one_div_le_one_div_of_le (by positivity) hx)
  have hc : 160*Real.exp (51*A-γ*A^2+C*A) ≤ Real.exp (-b*A)*Real.exp (-(120*A)) := by
    refine (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le).trans ?_
    rw [←Real.exp_add,←Real.exp_add,Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hγ).mp hu)
      (by linarith only [ha] : 0 ≤ A)]
  have hd : σ*Real.exp (-b*A) ≤ σ*Real.exp (-b*A)/s^3 :=
    le_div_self (by positivity) (by positivity) (pow_le_one₀ hs.le ht)
  calc
    _ = σ*(160*Real.exp (51*A-γ*A^2+C*A)) := by
      rw [Real.exp_add,sub_eq_add_neg,Real.exp_add,
        show Real.exp (51*A) = Real.exp A^51 by rw [←Real.exp_nat_mul];norm_num]
      unfold tailPrice
      ring
    _ ≤ σ*(Real.exp (-b*A)*Real.exp (-(120*A))) := mul_le_mul_of_nonneg_left hc hσ
    _ ≤ _ := by
      rw [←mul_assoc]
      exact mul_le_mul hd h₀ (Real.exp_pos _).le (by positivity)

end JetCut
end Gauge
end Critical.Shield.Method.Vary
