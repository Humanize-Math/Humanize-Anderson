import Critical.AnnulusPointBudget
import Critical.TransitHeatPartial


noncomputable section
namespace Critical.Tangent.Reading
open PAM4D FixedMass MeasureTheory Modes Lifts Match TwoLoop.Physical TwoLoop.Return.Difference
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance annularPointColumnFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem jump_right (hu : a.S ≤ 1) (D : Op) (x : X) {L : ℝ}
    (hD : ‖D (a.G z (Backheat.pulse a x.2))‖ ≤ a.S*L) :
    ‖jump a z D x‖ ≤ 4*a.S*(pulseCost/β*L) := by
  have ha := a.positive
  have hb := a.pos
  have hp := pulseCost_nn
  have hD' : ‖D (a.G z (Reading.pulse a x.2))‖ ≤ L := by
    change ‖D (a.G z ((a.S:ℂ) • Reading.pulse a x.2))‖ ≤ _ at hD
    rw [map_smul,map_smul,norm_smul,Complex.norm_real,Real.norm_of_nonneg ha.le] at hD
    exact le_of_mul_le_mul_left hD ha
  have hc : a.S^3 / a.base^2 ≤ 4*a.S := by
    rw [div_le_iff₀ (sq_pos_of_pos a.base_pos)]
    calc
      _ = a.S * a.S^2 := by ring
      _ ≤ a.S * (2*a.base)^2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ ha.le (base_lower a hu) 2) ha.le
      _ = _ := by ring
  rw [jump,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul hc ((norm_inner_le_norm _ _).trans
    (mul_le_mul (response_budget a z hu x.1) hD' (norm_nonneg _) (by positivity)))
    (norm_nonneg _) (by positivity)

theorem column_budget (hu : a.S ≤ 1) (x : UnitTorus) :
    ‖a.G z (Backheat.pulse a x)‖ ≤ a.S*(pulseCost/β) := by
  change ‖a.G z ((a.S:ℂ) • Reading.pulse a x)‖ ≤ _
  rw [map_smul,norm_smul,Complex.norm_real,Real.norm_of_nonneg a.positive.le]
  exact mul_le_mul_of_nonneg_left (response_budget a z hu x) a.positive.le

theorem jump_scale (c : ℝ) (T : Op) (x : X) :
    jump a z (c • T) x = (c:ℂ) * jump a z T x := by
  simp only [jump,ContinuousLinearMap.smul_apply,←Complex.coe_smul,inner_smul_right]
  ring

end Critical.Tangent.Reading
