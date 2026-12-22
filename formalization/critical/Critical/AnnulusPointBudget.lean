import Critical.AnnulusPointRestart


noncomputable section
namespace Critical.Tangent.Reading
open PAM4D FixedMass MeasureTheory Modes Lifts Match TwoLoop.Physical TwoLoop.Return.Difference
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance annularPointBudgetFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 180000

local notation "I" => Grid 4
variable {G : KineticMatrix} {t R : ℝ} {f : I → ℝ}


local notation "Op" => UnitTorusOperator
variable {T : Op}


open Trajectory.FirstContact RealAxis
variable {Y : Type} [MeasurableSpace Y] {β : ℝ} (a b : Contact Y β)
local notation "H" => UnitTorusL2



open Shield.Method.Vary.Gauge.Shot
local notation "State" => Trajectory.Body
variable (z : Y)
local notation "X" => UnitTorus × UnitTorus

theorem base_lower (hu : a.S ≤ 1) : a.S ≤ 2*a.base := by
  have ha := a.positive
  have he : Real.exp (-a.S) ≤ 1/(a.S+1) := by
    rw [Real.exp_neg,one_div]
    exact (inv_le_inv₀ (Real.exp_pos _) (by positivity)).mpr (Real.add_one_le_exp _)
  rw [a.base_eq]
  have hc : 1/(a.S+1) ≤ 1-a.S/2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [mul_le_of_le_one_right ha.le hu]
  linarith only [he,hc]

def pulseCost := 16 * exists_physicalHeatVector_norm_le_inverse.choose

theorem pulseCost_nn : 0 ≤ pulseCost :=
  mul_nonneg (by norm_num) exists_physicalHeatVector_norm_le_inverse.choose_spec.1

theorem pulse_budget (hu : a.S ≤ 1) (x : UnitTorus) :
    ‖pulse a x‖ ≤ pulseCost/a.S := by
  have ha := a.positive
  refine (exists_physicalHeatVector_norm_le_inverse.choose_spec.2
    (by positivity : 0 < a.S / 16) (by linarith only [hu]) x).trans_eq ?_
  unfold pulseCost
  field_simp
  ring

theorem response_budget (hu : a.S ≤ 1) (x : UnitTorus) :
    ‖a.G z (pulse a x)‖ ≤ pulseCost/β := by
  have ha := a.positive
  have hb := a.pos
  refine ((a.G z).le_opNorm _).trans ((mul_le_mul (a.solve z).choose_spec.2
    (pulse_budget a hu x) (norm_nonneg _) (by positivity)).trans_eq ?_)
  field_simp
  ring

theorem jump_budget (hu : a.S ≤ 1) (D : Op) (x : X) :
    ‖jump a z D x‖ ≤ 4*(pulseCost/β)^2*a.S*‖D‖ := by
  have ha := a.positive
  have hb := a.pos
  have hp := pulseCost_nn
  have hc : a.S^3 / a.base^2 ≤ 4*a.S := by
    rw [div_le_iff₀ (sq_pos_of_pos a.base_pos)]
    calc
      _ = a.S * a.S^2 := by ring
      _ ≤ a.S * (2*a.base)^2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ ha.le (base_lower a hu) 2) ha.le
      _ = _ := by ring
  rw [jump,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul hc ((norm_inner_le_norm _ _).trans
    (mul_le_mul (response_budget a z hu x.1) ((D.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (response_budget a z hu x.2) (norm_nonneg _)))
      (norm_nonneg _) (by positivity))) (norm_nonneg _) (by positivity)).trans_eq ?_
  ring

end Critical.Tangent.Reading
