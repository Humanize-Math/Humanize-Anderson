import Critical.TangentFlowSpaceTerms


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextFlowSpaceChargeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance ovSpaceChargeProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
variable {r d b C A B g H : ℝ} {n : ℕ} {u : ℂ}
open scoped ENNReal

def overhead (C r : ℝ) := 1024*r^4*Real.exp 2*C^7

theorem CellBudget.powers (h : CellBudget s r C) (hn : n ≤ 7) :
    Real.exp 2*C^n ≤ overhead C r := by
  have hc := h.cost
  have hr := h.large
  have hd := zero_lt_one.trans_le hc
  rw [overhead,mul_assoc _ (Real.exp _) _]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hc hn) (Real.exp_pos _).le).trans
    (le_mul_of_one_le_left (by positivity)
    (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hr)))

theorem CellBudget.one (h : CellBudget s r C) : 1 ≤ overhead C r :=
  le_trans (by simp)
    (h.powers (n:=0) (by decide))

theorem One.weighted {F : Tap → ℂ} (h : One s r A F) (hc : CellBudget s r C) :
    meanWeight s (fun p => F (sample p)) ≤ overhead C r*A := by
  have hs := hc.positive
  have he := (h 0).nonneg
  have ha : 0 ≤ A := by simpa [hs.ne'] using mul_nonneg he (pow_nonneg hs.le 3)
  unfold meanWeight
  refine (hc.sum_weighted (A:=Real.exp 2*(A/s^3)*(1024*s*r^4)) (by positivity)
    (fun p => mul_nonneg (hs.le.trans (char_weight hs _).1) (norm_nonneg _)) ?_).trans ?_
  · intro p
    exact (h p).weighted hc _ (by rw [dist_zero_right,← dist_eq_norm]) (by decide : 1 ≤ 7)
  have he' : C ≤ C^7 := le_self_pow₀ hc.cost (by decide)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left he' (by positivity : 0 ≤ 1024*r^4*Real.exp 2)) ha)
  field_simp
  ring

theorem Two.weighted {U : Tap → Slot Ω}
    (h : Two s r A (fun x y => d2 μ (U x) (U y))) (hc : CellBudget s r C) :
    charge₂ μ U s ≤ s*(overhead C r*A) := by
  have hs := hc.positive
  have he := (h 0 0).nonneg
  have ha : 0 ≤ A := by simpa [hs.ne'] using mul_nonneg he (pow_nonneg hs.le 6)
  unfold charge₂
  refine (hc.sum_double (A:=Real.exp 2*(A/s^6)*(1024*s*r^4)) (by positivity)
    (fun p => mul_nonneg (hs.le.trans (char_weight hs _).1) (norm_nonneg _)) ?_).trans ?_
  · intro p
    refine (h p.1 p.2).weighted hc _ ?_ (by decide : 3 ≤ 7)
    rw [dist_zero_right,← dist_eq_norm,span₂,legs]
    exact (le_add_of_nonneg_left dist_nonneg).trans (le_add_of_nonneg_left dist_nonneg)
  have he' : C^3 ≤ C^7 := pow_le_pow_right₀ hc.cost (by decide)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he'
      (by positivity : 0 ≤ 1024*r^4*Real.exp 2)) ha) hs.le)
  field_simp
  ring

end Warm

end Critical.Tangent.Cubic
