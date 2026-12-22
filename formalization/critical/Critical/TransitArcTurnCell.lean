import Critical.TangentFlowSpaceNear
noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance arcTurnCellInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance arcTurnCellProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
variable {r d b C A B g H : ℝ} {n : ℕ} {u : ℂ}
open scoped ENNReal

variable {v : ℂ} {ε : ℝ}

theorem min_fourth {x y w : ℝ} (ha : 0 ≤ A) (he : 0 ≤ ε) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hu : w ≤ A*ε^4) (hv : w ≤ A*(x^4+y^4)) :
    w ≤ A*ε*(x^3+y^3) := by
  rcases le_total ε x with h|h
  · rw [pow_succ,mul_comm (ε^3),← mul_assoc] at hu
    exact hu.trans (mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ he h 3).trans (le_add_of_nonneg_right (by positivity))) (by positivity))
  rcases le_total ε y with h'|h'
  · rw [pow_succ,mul_comm (ε^3),← mul_assoc] at hu
    exact hu.trans (mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ he h' 3).trans (le_add_of_nonneg_left (by positivity))) (by positivity))
  rw [mul_assoc,mul_add,mul_comm ε,mul_comm ε]
  rw [pow_succ x 3,pow_succ y 3] at hv
  exact hv.trans (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left h (by positivity)) (mul_le_mul_of_nonneg_left h' (by positivity))) ha)

def Joint (s r d A ε : ℝ) (u v : ℂ) : Prop :=
  Near s r d A u ∧ Near s r d A v ∧ ‖v-u‖ ≤ A*ε^4

theorem Joint.decay (h : Joint s r d A ε u v) (hc : CellBudget s r C) (he : 0 ≤ ε) :
    ‖v-u‖ ≤ 2*Real.exp 2*A*ε*(Real.exp (-(3*(d/(r*Real.sqrt s)/2))) + s^15) := by
  have ha := h.1.nonneg
  have hs := hc.positive
  let x := d/(r*Real.sqrt s)/2
  have hf : 1 ≤ 2*Real.exp 2 := by linarith only [Real.add_one_le_exp 2]
  have hp := mul_le_mul_of_nonneg_right (le_mul_of_one_le_left ha hf) (pow_nonneg he 4)
  have ht := (norm_sub_le v u).trans (add_le_add (h.2.1.full hs hc.large) (h.1.full hs hc.large))
  have hw : ‖v-u‖ ≤ 2*Real.exp 2*A*((Real.exp (-x))^4 + (s^5)^4) := by
    rw [← Real.exp_nat_mul,← pow_mul]
    push_cast
    rw [show 4*(-x) = -(2*(d/(r*Real.sqrt s))) by unfold x;ring]
    exact ht.trans_eq (by ring)
  have hx := min_fourth (by positivity) he (Real.exp_pos _).le (by positivity) (h.2.2.trans hp) hw
  rw [← Real.exp_nat_mul,← pow_mul] at hx
  push_cast at hx
  rwa [mul_neg] at hx

theorem Joint.plain (h : Joint s r d A ε u v) (hc : CellBudget s r C)
    (he : 0 ≤ ε) (hd : 0 ≤ d) (hn : n ≤ 7) :
    ‖v-u‖ ≤ 2*Real.exp 2*A*ε*cellProfile s r d n := by
  have ha := h.1.nonneg
  have hs := hc.positive
  have hr := zero_lt_one.trans_le hc.large
  refine (h.decay hc he).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  unfold cellProfile
  rw [← pow_mul]
  have ht : 0 ≤ d/(r*Real.sqrt s) := by positivity
  exact add_le_add (Real.exp_le_exp.mpr (by linarith only [ht]))
    (pow_le_pow_of_le_one hs.le hc.small (by omega))

theorem Joint.weighted (h : Joint s r d A ε u v) (hc : CellBudget s r C)
    (he : 0 ≤ ε) (x : UnitTorus) (hd : dist x 0 ≤ d) (hn : n ≤ 6) :
    charWeight s x*‖v-u‖ ≤ 2*Real.exp 2*A*ε*(16384*s*r^4)*cellProfile s r d n := by
  have ha := h.1.nonneg
  have hs := hc.positive
  have hr := zero_lt_one.trans_le hc.large
  refine (mul_le_mul_of_nonneg_left (h.decay hc he)
    (hs.le.trans (char_weight hs x).1)).trans ?_
  rw [mul_left_comm,mul_assoc (2*Real.exp 2*A*ε) _ (cellProfile s r d n)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [cellProfile,mul_add,mul_add]
  refine add_le_add ?_ ?_
  · have hh : 1 ≤ 2*r := by linarith only [hc.large]
    refine (mul_le_mul_of_nonneg_right (Near.exp_weight x hs hh hd)
      (Real.exp_pos _).le).trans_eq ?_
    rw [mul_assoc,← Real.exp_add]
    ring_nf
  refine (mul_le_mul_of_nonneg_right (Near.weight_cap x hs hc.small)
    (by positivity : 0 ≤ s^15)).trans ?_
  rw [← pow_mul,div_mul_eq_mul_div,div_le_iff₀ hs]
  refine le_trans (b:=3*s^(2*n+2)) (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one hs.le hc.small (by omega)) (by norm_num)) ?_
  rw [pow_add]
  have hw := mul_le_mul_of_nonneg_right (one_le_pow₀ (n:=4) hc.large)
    (show 0 ≤ s^(2*n)*s^2 by positivity)
  nlinarith only [hw,show 0 ≤ s^(2*n)*s^2 by positivity]

end Warm
end Critical.Tangent.Cubic
