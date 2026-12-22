import Critical.TangentFlowSpaceMatch
import Critical.TransitArcLoopTiles



noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance loopThreeChargeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance loopThreeProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
variable {r d b C A B g H : ℝ} {n : ℕ} {u : ℂ}
open scoped ENNReal


variable {U : Tap → Slot Ω} {T : ℝ}

def ThirdMoment (μ : Measure Ω) (U : Tap → Slot Ω) (s T : ℝ) :=
  ∃ r C A : ℝ, CellBudget s r C ∧ 0 ≤ A ∧ overhead C r*A ≤ T ∧
    Three s r A (fun x y z => d3 μ (U x) (U y) (U z))

theorem Valid.third_moment [IsProbabilityMeasure μ] (h : Valid μ U s g H T) (hg : 0 ≤ g) (hh : 0 ≤ H) :
    ThirdMoment μ U s (T*g^2*H) := by
  obtain ⟨r,C,A,hc,ha,ht,hu,h⟩ := h
  have hp : 1 ≤ massFactor A :=
    one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ ha)
  have he := h.costs hc.large hc.positive ha hg hh hu le_rfl
  have hl := one_le_mul_of_one_le_of_one_le hc.one hp
  have hx : overhead C r * massFactor A ≤ T := by
    linarith only [ht,hl,sq_nonneg (overhead C r * massFactor A - 1)]
  have hh' := zero_le_one.trans hp
  refine ⟨r,C,_,hc,mul_nonneg (mul_nonneg hh' (sq_nonneg _)) hh,?_,he.third'⟩
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hx (sq_nonneg _)) hh

theorem ThirdMoment.pay (h : ThirdMoment μ U s T) {L : ℝ} (hl : 0 ≤ L)
    (F : Ends → Ends → Ends → ℂ)
    (hf : ∀ p q z, ‖F p q z‖ ≤ L*dist (q.1-p.2) 0 ^ 4 *
      ‖d3 μ (U (sample p)) (U (sample q)) (U (sample z))‖) :
    (∫⁻ p, ∫⁻ q, ∫⁻ z, ‖F p q z‖ₑ ∂ν ∂ν ∂ν) ≤ ENNReal.ofReal (L*T*s^3) := by
  obtain ⟨r,C,A,hc,ha,ht,h₁⟩ := h
  have hs := hc.positive
  have hC := hc.cost
  have hr := hc.large
  let D := L*s*(Real.exp 2*(A/s^9)*(1024*s*r^4))
  have hd : 0 ≤ D := by unfold D;positivity
  refine le_trans (hc.sum_cell (A:=D*(C*s^2)^2*(C*s^2)^2) (by positivity) ?_)
    (ENNReal.ofReal_le_ofReal ?_)
  · intro p
    refine hc.sum_fan (A:=D*(C*s^2)^2) (by positivity) (dist p.1 p.2) 1 p.1 ?_
    intro q
    refine hc.sum_fan (A:=D) hd (span₂ p q) 3 p.1 ?_
    intro z
    rw [← ofReal_norm_eq_enorm]
    refine ENNReal.ofReal_le_ofReal ((hf p q z).trans ?_)
    have hx : dist (q.1-p.2) 0 ≤ span₃ p q z := by
      rw [dist_zero_right,← dist_eq_norm,dist_comm q.1 p.2]
      exact (dist_triangle p.2 p.1 q.1).trans (by
        rw [dist_comm p.2 p.1,span₃,span₂,legs,legs]
        linarith only [dist_nonneg (x:=p.1) (y:=q.2),dist_nonneg (x:=p.1) (y:=z.1),
          dist_nonneg (x:=p.1) (y:=z.2)])
    have he := (h₁ p q z).weighted hc _ hx (by decide : 5 ≤ 7)
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (char_weight hs _).2.2 hl) (norm_nonneg _)).trans ?_
    rw [← mul_assoc L,mul_assoc (L*s)]
    exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ L*s)).trans_eq (by unfold D span₃;ring)
  have he := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hc.cost (by decide : 5 ≤ 7))
    (show 0 ≤ 1024*r^4*Real.exp 2 by positivity)
  have hh := (mul_le_mul_of_nonneg_right he ha).trans ht
  exact le_trans (le_of_eq (by unfold D;field_simp;ring)) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hh hl) (show 0 ≤ s^3 by positivity))

end Warm
end Critical.Tangent.Cubic
