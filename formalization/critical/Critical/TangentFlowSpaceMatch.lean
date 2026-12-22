import Critical.TangentFlowSpaceFar


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextFlowSpaceMatchFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance ovSpaceMatchProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
variable {r d b C A B g H : ℝ} {n : ℕ} {u : ℂ}
open scoped ENNReal

/-! The permitted moments are those of single physical entries. The
connected estimates below require separation only beyond r times the
radius. All volume constants are explicit. -/

variable {U V D : Tap → Slot Ω} {J T : ℝ} [IsProbabilityMeasure μ]

def massFactor (A : ℝ) := 104*A^4
def cutFactor (A P : ℝ) := 18*P*A^2

def Valid (μ : Measure Ω) (U : Tap → Slot Ω) (s g H T : ℝ) : Prop :=
  ∃ r C A : ℝ, CellBudget s r C ∧ 1 ≤ A ∧
    2048000000*4000257*(overhead C r*massFactor A)^2 ≤ T ∧
    Strip μ U s g H A ∧ Separated μ U s r (massFactor A) g H

def Changed (μ : Measure Ω) (U V D : Tap → Slot Ω) (s g H J : ℝ) : Prop :=
  ∃ r C A P : ℝ, CellBudget s r C ∧ 1 ≤ A ∧ 0 ≤ P ∧
    8000514*overhead C r*cutFactor A P ≤ J ∧
    Strip μ U s g H A ∧ Strip μ V s g H A ∧ Strip μ D s g H (P*g^2) ∧
    Split μ U V D s r (cutFactor A P) g H

theorem Valid.costs (h : Valid μ U s g H T) (hg : 0 ≤ g) (hh : 0 ≤ H) :
    Costs μ U s T g H ∧
    charge₂ μ U s ≤ s*(T*g*H/4000257) ∧
    2048000000*(meanWeight s (spatialValue μ U) * amount μ U s) ≤ T*g*H/4000257 := by
  obtain ⟨r,C,A,hc,ha,ht,hu,h⟩ := h
  have hp : 1 ≤ massFactor A :=
    one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ ha)
  exact (h.costs hc.large hc.positive ha hg hh hu le_rfl).absorb hc hg hh hp ht

theorem Changed.costs (h : Changed μ U V D s g H J)
    (hg : 0 ≤ g) (hg' : g ≤ 1) (hh : 0 ≤ H) (ht : 1 ≤ T) :
    SwitchCost μ U V D g H s J ∧ amount μ D s ≤ J*(T*g*H)/8000514 := by
  obtain ⟨r,C,A,P,hc,ha,hp,hj,hu,hv,hd,h⟩ := h
  have he : 0 ≤ cutFactor A P := by unfold cutFactor;positivity
  exact (h.costs hc.large hc.positive hg hg' hh hu hv hd hp ha le_rfl).costs
    hc hg hh he ht hj

end Warm

end Critical.Tangent.Cubic
