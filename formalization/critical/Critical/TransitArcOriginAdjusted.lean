import Critical.TransitArcOriginPair

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcOriginAdjustedInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance arcOriginAdjustedTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Tangent.Origin TwoLoop.Physical

namespace Gauge



local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {v : Input} {σ ρ κ τ : ℝ}




open Outer.Residual
variable {E : Set (ℕ → Ω)}



open scoped ComplexConjugate

local notation "Bloc" => Tangent.Match.Velocity MatrixData
local notation "I" => Grid 4
local notation "e" => torusOperatorMode 1

namespace Room
open Cubic (Channels readings commonGap)
open Cubic.Warm
variable {x : State} (h : s.Room (-A,x,0)) (hw : ∀ᶠ u in 𝓝 (-A,x,(0:State)), s.Room u)
local notation "τ₀" => s.grid.logPoint (j+1)



variable {U V : (ℕ → Ω) → Op} {p : Shot.MotionData s U} {q₁ : Shot.MotionData s V}

include hw in
theorem switch_adjusted (hj : j < s.grid.k) (v : Input) (c d : ℝ)
    (h₁ : p.Transports (h.contact hj.le (s.grid.arc_right j)).G)
    (h₂ : q₁.Transports (h.contact hj (s.grid.arc_left (j+1))).G) :
    h.switchCharge hj v =
      jumpCharge ν₀ (h.adjustedForm U c hj.le (s.grid.arc_right j) v)
        (h.adjustedForm V d hj (s.grid.arc_left (j+1)) v) (radiusTime (τ₀)) := by
  have he := (h.form_calibrated U c hw hj.le (s.grid.arc_right j) v).differentiated h₁
  have hf := (h.form_calibrated V d hw hj (s.grid.arc_left (j+1)) v).differentiated h₂
  unfold switchCharge jumpCharge
  rw [he,hf]

end Room
end Gauge
end Critical.Shield.Method.Vary
