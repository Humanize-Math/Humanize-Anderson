import Critical.TangentFlowSpaceNear
import Critical.TangentFlowSpaceTree


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextFlowSpaceTermsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance ovSpaceTermsProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
variable {r d b C A B g H : ℝ} {n : ℕ} {u : ℂ}
open scoped ENNReal

/-! Each normalized physical heat entry has dimension (radius)⁻⁶.
Two more spatial endpoints are integrated for each added entry. -/

def span₂ (p q : Ends) := dist p.1 p.2 + legs p.1 q
def span₃ (p q z : Ends) := span₂ p q + legs p.1 z
def span₄ (p q z w : Ends) := span₃ p q z + legs p.1 w

def One (s r A : ℝ) (F : Tap → ℂ) : Prop :=
  ∀ p : Ends, Near s r (dist p.1 p.2) (A/s^3) (F (sample p))

def Two (s r A : ℝ) (F : Tap → Tap → ℂ) : Prop :=
  ∀ p q, Near s r (span₂ p q) (A/s^6) (F (sample p) (sample q))

def Three (s r A : ℝ) (F : Tap → Tap → Tap → ℂ) : Prop :=
  ∀ p q z, Near s r (span₃ p q z) (A/s^9) (F (sample p) (sample q) (sample z))

def Four (s r A : ℝ) (F : Tap → Tap → Tap → Tap → ℂ) : Prop :=
  ∀ p q z w, Near s r (span₄ p q z w) (A/s^12) (F (sample p) (sample q) (sample z) (sample w))

theorem One.size_bound {F : Tap → ℂ} (h : One s r A F) (hc : CellBudget s r C) :
    size F ≤ ENNReal.ofReal (Real.exp 2*C*A/s) := by
  have hs := hc.positive
  have he := (h 0).nonneg
  refine le_trans (hc.sum_cell (A:=Real.exp 2*(A/s^3)) (by positivity) ?_)
    (le_of_eq (congrArg ENNReal.ofReal (by field_simp;ring)))
  intro p
  rw [← ofReal_norm_eq_enorm]
  exact ENNReal.ofReal_le_ofReal ((h p).plain hc
    (by positivity) (by decide : 1 ≤ 7))

theorem Two.size_bound {F : Tap → Tap → ℂ} (h : Two s r A F) (hc : CellBudget s r C) :
    size₂ F ≤ ENNReal.ofReal (Real.exp 2*C^3*A) := by
  have hs := hc.positive
  have he := (h 0 0).nonneg
  let L := Real.exp 2*(A/s^6)
  have hl : 0 ≤ L := mul_nonneg (Real.exp_pos _).le he
  refine le_trans (hc.sum_cell (A:=L*(C*s^2)^2) (by positivity) ?_)
    (le_of_eq (congrArg ENNReal.ofReal (by unfold L;field_simp;ring)))
  intro p
  refine hc.sum_fan (A:=L) (by positivity) (dist p.1 p.2) 1 p.1 ?_
  intro q
  rw [← ofReal_norm_eq_enorm]
  exact ENNReal.ofReal_le_ofReal ((h p q).plain hc
    (by unfold span₂ legs;positivity) (by decide : 3 ≤ 7))

theorem Three.size_bound {F : Tap → Tap → Tap → ℂ} (h : Three s r A F) (hc : CellBudget s r C) :
    size₃ F ≤ ENNReal.ofReal (Real.exp 2*C^5*A*s) := by
  have hs := hc.positive
  have he := (h 0 0 0).nonneg
  let L := Real.exp 2*(A/s^9)
  have hl : 0 ≤ L := mul_nonneg (Real.exp_pos _).le he
  refine le_trans (hc.sum_cell (A:=L*(C*s^2)^2*(C*s^2)^2) (by positivity) ?_)
    (le_of_eq (congrArg ENNReal.ofReal (by unfold L;field_simp;ring)))
  intro p
  refine hc.sum_fan (A:=L*(C*s^2)^2) (by positivity) (dist p.1 p.2) 1 p.1 ?_
  intro q
  refine hc.sum_fan (A:=L) (by positivity) (span₂ p q) 3 p.1 ?_
  intro z
  rw [← ofReal_norm_eq_enorm]
  exact ENNReal.ofReal_le_ofReal ((h p q z).plain hc
    (by unfold span₃ span₂ legs;positivity) (by decide : 5 ≤ 7))

theorem Four.size_bound {F : Tap → Tap → Tap → Tap → ℂ} (h : Four s r A F) (hc : CellBudget s r C) :
    size₄ F ≤ ENNReal.ofReal (Real.exp 2*C^7*A*s^2) := by
  have hs := hc.positive
  have he := (h 0 0 0 0).nonneg
  let L := Real.exp 2*(A/s^12)
  have hl : 0 ≤ L := mul_nonneg (Real.exp_pos _).le he
  refine le_trans (hc.sum_cell (A:=L*(C*s^2)^2*(C*s^2)^2*(C*s^2)^2) (by positivity) ?_)
    (le_of_eq (congrArg ENNReal.ofReal (by unfold L;field_simp;ring)))
  intro p
  refine hc.sum_fan (A:=L*(C*s^2)^2*(C*s^2)^2) (by positivity) (dist p.1 p.2) 1 p.1 ?_
  intro q
  refine hc.sum_fan (A:=L*(C*s^2)^2) (by positivity) (span₂ p q) 3 p.1 ?_
  intro z
  refine hc.sum_fan (A:=L) (by positivity) (span₃ p q z) 5 p.1 ?_
  intro w
  rw [← ofReal_norm_eq_enorm]
  exact ENNReal.ofReal_le_ofReal ((h p q z w).plain hc
    (by unfold span₄ span₃ span₂ legs;positivity) (by decide : 7 ≤ 7))

end Warm

end Critical.Tangent.Cubic
