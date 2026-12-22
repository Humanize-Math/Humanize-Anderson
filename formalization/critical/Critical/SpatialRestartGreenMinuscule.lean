import Critical.SpatialRestartGreenSpeed

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Board.Green
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap
local instance greenMinusculeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 90000
local notation "UV" => UnitTorusL2
local notation "Op" => UnitTorusOperator
local notation "Fn" => C(UnitTorus, ℝ)
local notation "PT" => UnitTorus × UnitTorus
open Shot.Thermal Tangent Decay
variable {Y : Type} [MeasurableSpace Y] {β τ r κ C D L : ℝ} {a b : Contact Y β}

variable {A N X Y t v P Z γ E : ℝ}

def allowance (c A : ℝ) := Real.exp (-((c+30)*A))

theorem allowance_le {c : ℝ} (hc : 0 ≤ c) (ha : 0 ≤ A) : allowance c A ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))

theorem exp_low (hn : 1 ≤ N) (ha : N ≤ A) {r : ℝ} (hr : -1 ≤ r) :
    Real.exp (-A) ≤ N^r := by
  have hp := zero_lt_one.trans_le hn
  refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le hn hr)
  rw [Real.rpow_neg_one,Real.exp_neg]
  exact inv_anti₀ hp (by linarith only [ha,Real.add_one_le_exp A])

theorem allowance_pay {c H T : ℝ} (hH : 0 ≤ H) (hn : 1 ≤ N) (ha : N ≤ A)
    (ht : T ≤ Real.exp (c*A)*H) :
    allowance c A*T ≤ N^(-1/5:ℝ)*H := by
  refine (mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le).trans ?_
  rw [←mul_assoc,←Real.exp_add]
  exact mul_le_mul_of_nonneg_right ((Real.exp_le_exp.mpr (by
    linarith only [ha,hn])).trans (exp_low hn ha (by norm_num))) hH

theorem allowance_field {c : ℝ} (hc : 0 ≤ c) (hn : 1 ≤ N) (ha : N ≤ A)
    (hx : X ≤ Real.exp (20*A)) :
    X*allowance c A ≤ N^(-1/3:ℝ) := by
  refine (mul_le_mul_of_nonneg_right hx (Real.exp_pos _).le).trans ?_
  rw [←Real.exp_add]
  exact (Real.exp_le_exp.mpr (by linarith only [ha,hn,mul_nonneg hc ((zero_le_one.trans hn).trans ha)])).trans (exp_low hn ha (by norm_num))

theorem tiny_bill (c : ℝ) (hg : 0 < γ) (D : ℝ) :
    ∀ᶠ A in atTop, 2*Real.exp (8*A)*D*Real.exp (-(γ*(A/2)^2)) ≤ allowance c A := by
  filter_upwards [eventually_ge_atTop ((c+39)*4/γ),eventually_ge_atTop (0:ℝ),
    Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (2*D))] with A hh ha ht
  have hm := mul_le_mul_of_nonneg_right ((div_le_iff₀ hg).mp hh) ha
  rw [mul_right_comm (2:ℝ),mul_assoc]
  refine (mul_le_mul_of_nonneg_right ht (by positivity)).trans ?_
  rw [allowance,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  linarith only [hm]

theorem tiny_return (hX : 0 ≤ X) (hY : 0 ≤ Y) (hz : 1 ≤ L)
    (hb : 0 < v) (hv : v^2 ≤ t)
    (hD : 0 ≤ D) (hw : X*D*Z ≤ E) (hZ : 0 ≤ Z) :
    Y*(X*(D/t*Z)) ≤ L*Y/v^2*E := by
  calc
    _ = Y/t*(X*D*Z) := by ring
    _ ≤ L*Y/v^2*E := by
      have h := le_mul_of_one_le_left hY hz
      exact mul_le_mul (div_le_div₀ (hY.trans h) h (pow_pos hb _) hv) hw
        (by positivity) (by have := zero_le_one.trans hz; positivity)

end Critical.Shield.Method.Vary.Gauge.Board.Green
