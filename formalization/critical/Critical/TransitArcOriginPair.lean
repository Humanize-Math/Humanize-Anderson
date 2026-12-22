import Critical.TransitArcOriginSwitch
import Critical.TransitArcOriginFlow
import Critical.TangentFlowSpaceAdapted

noncomputable section
namespace Critical.Tangent.Cubic.Warm
open PAM4D FixedMass MeasureTheory
open scoped FixedMass
set_option maxHeartbeats 260000
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {U V : Tap → Slot Ω} {Y Z : Channels Ω} {s : ℝ}

def jumpCharge (μ : Measure Ω) (U V : Tap → Slot Ω) (s : ℝ) :=
  meanWeight s (spatialMean μ V - spatialMean μ U)

theorem jump_charge (hu : Line μ U) (hv : Line μ V) (s : ℝ) :
    amount μ (switch Set.univ U V) s = jumpCharge μ U V s := by
  have he : spatialMean μ (switch Set.univ U V) = spatialMean μ V - spatialMean μ U := by
    funext z
    let l := sample z
    change avg μ (Set.univ.indicator ((V l).tangent - (U l).tangent)) =
      avg μ (V l).tangent - avg μ (U l).tangent
    simp only [Set.indicator_univ,avg,Pi.sub_def]
    exact integral_sub (hv.evaluate l).finite (hu.evaluate l).finite
  unfold amount jumpCharge meanWeight
  rw [he]

end Critical.Tangent.Cubic.Warm

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcOriginHomeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance arcOriginHomeTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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


def switchCharge (hj : j < s.grid.k) (v : Input) :=
  jumpCharge ν₀ (h.heatedForm hj.le (s.grid.arc_right j) v)
    (h.heatedForm hj (s.grid.arc_left (j+1)) v) (radiusTime (τ₀))

include hw in
theorem switch_estimate (hj : j < s.grid.k) (σ : ℝ) (X : Bloc) :
    ‖h.kineticTrace σ X (j+1) (τ₀) - h.kineticTrace σ X j (τ₀)‖ ≤
      4000257*(20480*(2048*h.switchCharge hj (forward σ x.2.1 X))) := by
  let v := forward σ x.2.1 X
  have hl := s.grid.arc_right j
  have hr := s.grid.arc_left (j+1)
  have hc : radiusTime (τ₀) ≤ 1 := by rw [jump_clock hj]; exact s.grid.unit _ hj
  have hu := h.form_line hw hj.le hl v
  have hv := h.form_line hw hj hr v
  have hm := switch_matrix hu hv (h.form_bands hj.le hl σ X) (h.form_bands hj hr σ X)
    (Alarm.Mass.pos _) hc
  rw [jump_charge hu hv,map_sub] at hm
  exact hm

end Room
end Gauge
end Critical.Shield.Method.Vary
