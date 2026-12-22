import Critical.TransitArcLoopTap
import Critical.TransitArcLoopMoment
import Critical.TransitArcLoopQuartic
noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance loopSpatialFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance loopSpatialProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
variable {r d b C A B g H : ℝ} {n : ℕ} {u : ℂ}
open scoped ENNReal


variable {U : Tap → Slot Ω} {V : Channels Ω} {T : ℝ}

open Feed (variation)

theorem ThirdMoment.doubled [IsFiniteMeasure μ] (h : ThirdMoment μ U s T) (hu : Line μ U)
    (ht : 0 ≤ T) (hs : 0 < s) (hv : bands U = slots s V) (l j k : I) :
    let F i := variation μ (slots s V) i l j
    ‖angular F (k+k) - 4*angular F k‖ ≤ (256*T*s^3)*frequency k^2 := by
  intro F
  have he := line_sum hu l j (side k) mult
  rw [hv,angular_four (fun i => variation μ (slots s V) i l j)] at he
  refine le_trans (read_bound
    (by positivity : 0 ≤ 256*frequency k^2*T*s^3)
    (he.trans (h.pay (by positivity : 0 ≤ 256*frequency k^2) _ ?_))) (le_of_eq (by ring))
  exact fun p q z => angular_phases k l j p q z _

end Warm
end Critical.Tangent.Cubic
