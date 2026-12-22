import Critical.SpatialRestartGreenPowers
import Critical.AnnulusPointRoute
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Board.Green
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap
local instance greenBudgetFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 90000
local notation "UV" => UnitTorusL2
local notation "Op" => UnitTorusOperator
local notation "Fn" => C(UnitTorus, ℝ)
local notation "PT" => UnitTorus × UnitTorus
open Shot.Thermal Tangent Decay
variable {Y : Type} [MeasurableSpace Y] {β τ r κ C D L : ℝ} {a b : Contact Y β}

variable {N R E H T B : ℝ} (q : Scheme β B)

def feeTotal :=
  let D := radialCost (half_pos q.positive)
  q.L^2*10*D + q.L^2*3 + (1 + q.L^2*D)

def Ready (N : ℝ) : Prop := 1 ≤ N ∧ 8*feeTotal q ≤ N^(1/100:ℝ)

theorem ready : ∀ᶠ N in atTop, Ready q N :=
  (eventually_ge_atTop (1:ℝ)).and ((tendsto_rpow_atTop
    (by norm_num : (0:ℝ) < 1/100)).eventually (eventually_ge_atTop _))

theorem budget (hn : Ready q N) (hr : 0 ≤ R) (hu : R ≤ N^(1/10000:ℝ))
    (hH : 0 ≤ H) (hT : E*T ≤ N^(-1/5:ℝ)*H) :
    bill q R (N^(-1/3:ℝ)) E (N^(1/100:ℝ)*H) T + rareBill q R (N^(-1/5:ℝ)*H) ≤
      reserve N H := by
  have hp := zero_lt_one.trans_le hn.1
  let D := radialCost (half_pos q.positive)
  have hD : 0 ≤ D := radialCost_nn _
  have h₀ : N^(-1/5:ℝ)*H ≤ 1*(N^(-7/50:ℝ)*H) := by
    rw [one_mul]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hn.1 (by norm_num)) hH
  unfold bill rareBill
  rw [mul_add]
  have hi := add_le_add (add_le_add (standard_power (L:=q.L) hn.1 hr hu hH hD)
    (correction_power (L:=q.L) hn.1 hr hu hH hT))
    (add_le_add h₀ (rare_power (L:=q.L) hn.1 hr hu hH hD))
  rw [←add_mul,←add_mul,←add_mul] at hi
  refine hi.trans ?_
  unfold reserve
  rw [le_div_iff₀ (by norm_num),←mul_assoc]
  calc
    _ = (8*feeTotal q)*N^(-7/50:ℝ)*H := by unfold feeTotal D; ring
    _ ≤ N^(1/100:ℝ)*N^(-7/50:ℝ)*H := by gcongr; exact hn.2
    _ ≤ _ := by
      rw [← Real.rpow_add hp,← Real.rpow_add hp]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hn.1 (by norm_num)) hH

end Critical.Shield.Method.Vary.Gauge.Board.Green
