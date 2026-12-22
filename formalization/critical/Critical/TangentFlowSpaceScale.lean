import Critical.TangentFlowWarmConstant
import FixedMass.CumulantCrudeGeometry


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextFlowSpaceScaleFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 650000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

namespace Warm
set_option synthInstance.maxSize 1024
open ProbabilityTheory
open scoped NNReal
local notation "χ" => compactTorusCharacter 1

local notation "ν" => Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus)
variable {s : ℝ} {Q : Measure UnitTorus}
local instance ovSpaceScaleProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
variable {r d b C A B g H : ℝ} {n : ℕ} {u : ℂ}
open scoped ENNReal

/-! Each physical edge has a location on each side. The floor is kept
through all integrations, including the weighted estimates. -/
def cellProfile (s r d : ℝ) (n : ℕ) :=
  Real.exp (-(d/(r*Real.sqrt s))) + (s^2)^n

def cell (s r : ℝ) (x y : UnitTorus) := cellProfile s r (dist x y) 1

theorem profile_pos (s r d : ℝ) (n : ℕ) : 0 < cellProfile s r d n := by
  unfold cellProfile; positivity

theorem cell_pos (s r : ℝ) (x y : UnitTorus) : 0 < cell s r x y :=
  profile_pos _ _ _ _

theorem profile_split (s r d e : ℝ) (n m : ℕ) :
    cellProfile s r (d+e) (n+m) ≤ cellProfile s r d n * cellProfile s r e m := by
  unfold cellProfile
  rw [add_div,neg_add,Real.exp_add,pow_add,add_mul,mul_add,mul_add]
  exact add_le_add (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left (by positivity))

structure CellBudget (s r C : ℝ) : Prop where
  positive : 0 < s
  small : s ≤ 1
  large : 1 ≤ r
  cost : 1 ≤ C
  price : ∀ x, (∫ y : UnitTorus, cell s r x y) ≤ C*s^2

theorem cell_cont (s r : ℝ) :
    Continuous (fun p : Ends => cell s r p.1 p.2) := by
  unfold cell cellProfile; fun_prop

theorem cell_integrable (s r : ℝ) (x : UnitTorus) : Integrable (cell s r x) :=
  ((cell_cont s r).comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- Increasing the localization radius by a factor r costs only r⁴ per
endpoint, uniformly down to the microscopic scale. -/
theorem cell_budget :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {s r : ℝ}, 0 < s → s ≤ 1 → 1 ≤ r →
      CellBudget s r (B*r^4) := by
  obtain ⟨B,hB,hb⟩ := exists_integral_unitTorus_radial_exp_le (by norm_num : (0:ℝ) < 1)
  refine ⟨B+1,le_add_of_nonneg_left hB,?_⟩
  intro s r hs hu hr
  have hp := zero_lt_one.trans_le hr
  have h₄ := one_le_pow₀ (n:=4) hr
  refine ⟨hs,hu,hr,one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left hB) h₄,?_⟩
  intro x
  let f (z : UnitTorus) := Real.exp (-(1*(dist z 0/(r*Real.sqrt s))))
  have he (y : UnitTorus) : cell s r x y = f (y-x) + s^2 := by
    rw [cell,cellProfile,pow_one]
    unfold f
    rw [one_mul,dist_zero_right,← dist_eq_norm,dist_comm]
  have hi : Continuous (fun y => f (y-x)) := by unfold f;fun_prop
  simp_rw [he]
  rw [integral_add (hi.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (integrable_const _),integral_sub_right_eq_self,integral_const,Measure.real,measure_univ,
    ENNReal.toReal_one,one_smul]
  refine (add_le_add (hb (show 0 < r*Real.sqrt s by positivity)) le_rfl).trans ?_
  rw [mul_pow,show Real.sqrt s ^ 4 = s^2 by
    rw [show Real.sqrt s ^ 4 = (Real.sqrt s ^ 2)^2 by ring,Real.sq_sqrt hs.le]]
  linarith only [mul_le_mul_of_nonneg_right h₄ (sq_nonneg s)]

def fan (s r : ℝ) (x : UnitTorus) (p : Ends) := cell s r x p.1 * cell s r x p.2

theorem fan_pos (s r : ℝ) (x : UnitTorus) (p : Ends) : 0 < fan s r x p :=
  mul_pos (cell_pos _ _ _ _) (cell_pos _ _ _ _)

theorem fan_int (s r : ℝ) (x : UnitTorus) : Integrable (fan s r x) (ν) :=
  (cell_integrable s r x).mul_prod (cell_integrable s r x)

theorem CellBudget.fan_price (h : CellBudget s r C) (x : UnitTorus) :
    (∫ p, fan s r x p ∂ν) ≤ (C*s^2)^2 := by
  unfold fan
  rw [integral_prod_mul (cell s r x) (cell s r x),← sq]
  exact pow_le_pow_left₀ (integral_nonneg (fun _ => (cell_pos _ _ _ _).le)) (h.price x) _

theorem CellBudget.first_price (h : CellBudget s r C) :
    (∫ p, cell s r p.1 p.2 ∂ν) ≤ C*s^2 := by
  rw [integral_prod _ ((cell_cont s r).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))]
  refine (integral_mono_of_nonneg (.of_forall fun _ => integral_nonneg
    (fun _ => (cell_pos _ _ _ _).le)) (integrable_const (C*s^2)) (.of_forall h.price)).trans ?_
  simp

end Warm

end Critical.Tangent.Cubic
