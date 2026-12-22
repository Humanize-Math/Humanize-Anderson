import Critical.TangentFlowSpaceCharge
import Critical.TangentFlowWarmJump


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextFlowSpaceCostsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance ovSpaceCostsProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
variable {r d b C A B g H : ℝ} {n : ℕ} {u : ℂ}
open scoped ENNReal

variable {U V D : Tap → Slot Ω} {J T : ℝ}

structure PointCosts (μ : Measure Ω) (U : Tap → Slot Ω) (s r A g H : ℝ) : Prop where
  first  : One s r (A*g) (fun a => avg μ (U a).value)
  first' : One s r (A*H) (fun a => avg μ (U a).tangent)
  second : Two s r (A*g^2) (fun a b => pair μ (U a).value (U b).value)
  second' : Two s r (A*g*H) (fun a b => d2 μ (U a) (U b))
  third : Three s r (A*g^3) (fun a b c => triple μ (U a).value (U b).value (U c).value)
  third' : Three s r (A*g^2*H) (fun a b c => d3 μ (U a) (U b) (U c))
  fourth' : Four s r (A*g^3*H) (fun a b c d => d4 μ (U a) (U b) (U c) (U d))

namespace PointCosts
variable (h : PointCosts μ U s r A g H) (hc : CellBudget s r C)
  (hg : 0 ≤ g) (hh : 0 ≤ H) (ha : 1 ≤ A)
include h hc hg hh ha

theorem costs (ht : overhead C r*A ≤ T) : Costs μ U s T g H := by
  have hs := hc.positive
  have hp := zero_le_one.trans ha
  have h₁ : Real.exp 2*C*A ≤ T := by
    simpa using (mul_le_mul_of_nonneg_right (hc.powers (n:=1) (by decide)) hp).trans ht
  have h₃ := (mul_le_mul_of_nonneg_right (hc.powers (n:=3) (by decide)) hp).trans ht
  have h₅ := (mul_le_mul_of_nonneg_right (hc.powers (n:=5) (by decide)) hp).trans ht
  have h₇ := (mul_le_mul_of_nonneg_right (hc.powers (n:=7) (by decide)) hp).trans ht
  refine ⟨((h.first.size_bound hc).trans (ENNReal.ofReal_le_ofReal ?_)),
    ((h.first'.size_bound hc).trans (ENNReal.ofReal_le_ofReal ?_)),
    ((h.second.size_bound hc).trans (ENNReal.ofReal_le_ofReal ?_)),
    ((h.second'.size_bound hc).trans (ENNReal.ofReal_le_ofReal ?_)),
    ((h.third.size_bound hc).trans (ENNReal.ofReal_le_ofReal ?_)),
    ((h.third'.size_bound hc).trans (ENNReal.ofReal_le_ofReal ?_)),
    ((h.fourth'.size_bound hc).trans (ENNReal.ofReal_le_ofReal ?_))⟩
  all_goals simp only [← mul_assoc]
  all_goals gcongr

theorem absorb (ht : 2048000000*4000257*(overhead C r*A)^2 ≤ T) :
    Costs μ U s T g H ∧
    charge₂ μ U s ≤ s*(T*g*H/4000257) ∧
    2048000000*(meanWeight s (spatialValue μ U) * amount μ U s) ≤ T*g*H/4000257 := by
  let L := overhead C r*A
  have hl : 1 ≤ L := one_le_mul_of_one_le_of_one_le hc.one ha
  have hs := hc.positive
  have hiL : 2048000000*4000257*L^2 ≤ T := ht
  have hu : 4000257*L ≤ T := by linarith only [hiL,hl,sq_nonneg (L-1)]
  refine ⟨h.costs hc hg hh ha (by change L ≤ T; linarith only [hu,hl]),?_,?_⟩
  · refine (h.second'.weighted hc).trans (mul_le_mul_of_nonneg_left ?_ hs.le)
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 4000257)]
    exact le_trans (le_of_eq (by unfold L;ring)) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hu hg) hh)
  have he : 0 ≤ meanWeight s (spatialValue μ U) :=
    integral_nonneg (fun _ => mul_nonneg (hs.le.trans (char_weight hs _).1) (norm_nonneg _))
  have hi : 0 ≤ amount μ U s :=
    integral_nonneg (fun _ => mul_nonneg (hs.le.trans (char_weight hs _).1) (norm_nonneg _))
  have hw : meanWeight s (spatialValue μ U) ≤ overhead C r*(A*g) :=
    h.first.weighted hc
  have hv : amount μ U s ≤ overhead C r*(A*H) := h.first'.weighted hc
  refine (mul_le_mul_of_nonneg_left (mul_le_mul hw hv hi (he.trans hw))
    (by norm_num : (0:ℝ) ≤ 2048000000)).trans ?_
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 4000257)]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ht hg) hh)

end PointCosts

structure PointSwitch (μ : Measure Ω) (U V D : Tap → Slot Ω)
    (s r A g H : ℝ) : Prop where
  first' : One s r (A*g*H) (fun a => avg μ (D a).tangent)
  pair₁ : Two s r (A*g^3*H) (fun a b => d2 μ (D a) (V b))
  pair₂ : Two s r (A*g^3*H) (fun a b => d2 μ (D a) (U b))
  term₁ : Three s r (A*g^3*H) (fun a b c => d3 μ (D a) (V b) (V c))
  term₂ : Three s r (A*g^3*H) (fun a b c => d3 μ (D a) (U b) (V c))
  term₃ : Three s r (A*g^3*H) (fun a b c => d3 μ (D a) (U b) (U c))

theorem PointSwitch.costs (h : PointSwitch μ U V D s r A g H) (hc : CellBudget s r C)
    (hg : 0 ≤ g) (hh : 0 ≤ H) (ha : 0 ≤ A) (ht : 1 ≤ T)
    (hj : 8000514*overhead C r*A ≤ J) :
    SwitchCost μ U V D g H s J ∧ amount μ D s ≤ J*(T*g*H)/8000514 := by
  have hs := hc.positive
  have hl : 0 ≤ overhead C r*A := mul_nonneg (zero_le_one.trans hc.one) ha
  have h₃ := (mul_le_mul_of_nonneg_right (hc.powers (n:=3) (by decide)) ha)
  have h₅ := (mul_le_mul_of_nonneg_right (hc.powers (n:=5) (by decide)) ha)
  have h₂ : Real.exp 2*C^3*(A*g^3*H) ≤ J*g^3*H/4 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 4)]
    have he : 4*(Real.exp 2*C^3*A) ≤ J := by linarith only [h₃,hl,hj]
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right he (pow_nonneg hg 3)) hh)
  have h₄ : Real.exp 2*C^5*(A*g^3*H)*s ≤ J*g^3*H*s/6 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 6)]
    have he : 6*(Real.exp 2*C^5*A) ≤ J := by linarith only [h₅,hl,hj]
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he (pow_nonneg hg 3)) hh) hs.le)
  refine ⟨⟨(h.pair₁.size_bound hc).trans (ENNReal.ofReal_le_ofReal h₂),
    (h.pair₂.size_bound hc).trans (ENNReal.ofReal_le_ofReal h₂),
    (h.term₁.size_bound hc).trans (ENNReal.ofReal_le_ofReal h₄),
    (h.term₂.size_bound hc).trans (ENNReal.ofReal_le_ofReal h₄),
    (h.term₃.size_bound hc).trans (ENNReal.ofReal_le_ofReal h₄)⟩,?_⟩
  refine (h.first'.weighted hc).trans ?_
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 8000514)]
  have he : 8000514*overhead C r*A ≤ J*T :=
    hj.trans (le_mul_of_one_le_right (by linarith only [hl,hj]) ht)
  rw [← mul_assoc J,← mul_assoc J]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right he hg) hh)

end Warm

end Critical.Tangent.Cubic
