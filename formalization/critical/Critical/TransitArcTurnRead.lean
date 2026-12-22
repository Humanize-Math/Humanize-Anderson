import Critical.TransitArcLoopUndo
import Critical.TransitArcTurnSize

noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance arcTurnReadInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance arcTurnReadProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
variable {r d b C A B g H : ℝ} {n : ℕ} {u : ℂ}
open scoped ENNReal

variable {v : ℂ} {ε : ℝ}


variable {U V : Tap → Slot Ω} [IsFiniteMeasure μ]

def raw₂ (μ : Measure Ω) (U : Tap → Slot Ω) (a b : Tap) :=
  pair μ (U a).value (U b).value
def pulse₂ (μ : Measure Ω) (U : Tap → Slot Ω) (a b : Tap) :=
  d2 μ (U a) (U b)
def pulse₃ (μ : Measure Ω) (U : Tap → Slot Ω) (a b c : Tap) :=
  d3 μ (U a) (U b) (U c)

theorem raw_pay (hu : Line μ U) (hv : Line μ V) (l : I) :
    ‖Feed.C μ (bands V) l - Feed.C μ (bands U) l‖ₑ ≤ size₂ (raw₂ μ V - raw₂ μ U) := by
  have hh {X : Tap → Slot Ω} (hx : Line μ X) (b : Tap) :
      Represent (E:=Fiber) (fun a => pair μ (X a).value (X b).value) :=
    hx.top.two_rep le_top (((hx.evaluate b).bounded).mono_exponent
      (show (1:ℝ≥0∞) ≤ ∞ from le_top))
  refine pay₂ (X:=raw₂ μ V - raw₂ μ U) (fun b => (hh hv b).sub (hh hu b))
    (fun a => ?_) (0,l) (l,0)
  change Represent (E:=Fiber) (fun b => raw₂ μ V a b - raw₂ μ U a b)
  simp only [raw₂,pair_swap μ (V a).value,pair_swap μ (U a).value]
  exact (hh hv a).sub (hh hu a)

theorem pulse_pay (hu : Line μ U) (hv : Line μ V) (l : I) :
    ‖Feed.marked μ (bands V) 0 l - Feed.marked μ (bands U) 0 l‖ₑ ≤
      size₂ (pulse₂ μ V - pulse₂ μ U) := by
  refine pay₂ (X:=pulse₂ μ V - pulse₂ μ U)
    (fun b => (hv.mark₂ (hv.evaluate b)).sub (hu.mark₂ (hu.evaluate b)))
    (fun a => ?_) (0,l) (l,0)
  change Represent (E:=Fiber) (fun b => pulse₂ μ V a b - pulse₂ μ U a b)
  simp only [pulse₂,d2_swap (V a),d2_swap (U a)]
  exact (hv.mark₂ (hv.evaluate a)).sub (hu.mark₂ (hu.evaluate a))

theorem third_pay (hu : Line μ U) (hv : Line μ V) (k l j : I) :
    ‖Feed.variation μ (bands V) k l j - Feed.variation μ (bands U) k l j‖ₑ ≤
      size₃ (pulse₃ μ V - pulse₃ μ U) := by
  have hh {X : Tap → Slot Ω} (hx : Line μ X) (b c : Tap) :=
    hx.mark₃ (hx.evaluate b) (hx.evaluate c)
  refine pay₃ (X:=pulse₃ μ V - pulse₃ μ U)
    (fun b c => (hh hv b c).sub (hh hu b c))
    (fun a c => ?_) (fun a b => ?_) (l,k) (k,j) (j,l)
  · simp only [Pi.sub_apply,pulse₃,d3_swap μ (V a),d3_swap μ (U a)]
    exact (hh hv a c).sub (hh hu a c)
  change Represent (E:=Fiber) (fun c => pulse₃ μ V a b c - pulse₃ μ U a b c)
  simp only [pulse₃,d3_cycle μ (V a) (V b),d3_cycle μ (U a) (U b)]
  exact (hh hv a b).sub (hh hu a b)

end Warm
end Critical.Tangent.Cubic
