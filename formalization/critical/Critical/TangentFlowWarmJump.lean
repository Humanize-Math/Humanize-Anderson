import Critical.TangentFlowWarmCosts
import Critical.TangentThirdWarmSwitch


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextFlowWarmJumpFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

namespace Warm
open scoped ENNReal ContinuousMap
local notation "ν" => Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus)

variable {U V D : Tap → Slot Ω} {J s g H : ℝ}

structure SwitchCost (μ : Measure Ω) (U V D : Tap → Slot Ω) (g H s J : ℝ) : Prop where
  pair₁ : size₂ (fun a b => d2 μ (D a) (V b)) ≤ ENNReal.ofReal (J*g^3*H/4)
  pair₂ : size₂ (fun a b => d2 μ (D a) (U b)) ≤ ENNReal.ofReal (J*g^3*H/4)
  term₁ : size₃ (fun a b c => d3 μ (D a) (V b) (V c)) ≤ ENNReal.ofReal (J*g^3*H*s/6)
  term₂ : size₃ (fun a b c => d3 μ (D a) (U b) (V c)) ≤ ENNReal.ofReal (J*g^3*H*s/6)
  term₃ : size₃ (fun a b c => d3 μ (D a) (U b) (U c)) ≤ ENNReal.ofReal (J*g^3*H*s/6)

theorem SwitchCost.spatial [IsFiniteMeasure μ] (h : SwitchCost μ U V D g H s J)
    (hu : Line μ U) (hv : Line μ V) (hd : Line μ D)
    (hs : 0 < s) (hj : 0 ≤ J) (hg : 0 ≤ g) (hh : 0 ≤ H) :
    Spatial μ (bands U) (bands V) (bands D) g H s J := by
  refine ⟨?_,?_,fun k => ?_,fun k => ?_,fun k => ?_⟩
  · exact read_bound (by positivity) ((hd.couple hv (0,0) (0,0)).trans h.pair₁)
  · exact read_bound (by positivity) ((hd.couple hu (0,0) (0,0)).trans h.pair₂)
  · exact read_bound (by positivity) ((hd.triplet hv hv (0,0) (0,k) (k,0)).trans h.term₁)
  · exact read_bound (by positivity) ((hd.triplet hu hv (0,k) (0,0) (k,0)).trans h.term₂)
  exact read_bound (by positivity) ((hd.triplet hu hu (k,0) (0,0) (0,k)).trans h.term₃)

def switch (F : Set Ω) (U V : Tap → Slot Ω) (a : Tap) := commonGap F (V a) (U a)

theorem SwitchCost.common [IsFiniteMeasure μ] {F : Set Ω}
    (h : SwitchCost μ U V (switch F U V) g H s J)
    (hu : Line μ U) (hv : Line μ V) (hf : MeasurableSet F)
    (hs : 0 < s) (hj : 0 ≤ J) (hg : 0 ≤ g) (hh : 0 ≤ H) :
    Spatial μ (bands U) (bands V) (bands (switch F U V)) g H s J :=
  h.spatial hu hv (hv.gap hu hf) hs hj hg hh

end Warm

end Critical.Tangent.Cubic
