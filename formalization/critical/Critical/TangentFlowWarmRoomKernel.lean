import Critical.TangentFlowWarmRoomForce
import Critical.TangentFlowWarmConstant

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ovNextPhysicalWarmRoomKernelInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance ovNextPhysicalWarmRoomKernelTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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
variable {E : Set (ℕ → Ω)} {x x' : UnitTorus} 



open scoped ComplexConjugate

local notation "Bloc" => Tangent.Match.Velocity MatrixData
local notation "I" => Grid 4
local notation "e" => torusOperatorMode 1

namespace Room
open Cubic (Channels readings commonGap)
open Cubic.Warm
variable (h : s.Room w)

/-- Prices on a single smooth time. The two-point term is integrated
over four physical endpoints. Its disconnected part is controlled by
separate weighted integrals of the two one-point functions. -/
def kernelFees (hj : j ≤ s.grid.k) (hy : y ∈ s.grid.arc j)
    (v : Input) (C : ℝ) : Prop :=
  let s := radiusTime y
  let K := C/4000257
  let U := h.heatedForm hj hy v
  charge₂ (ν₀) U s ≤ s*K ∧
  h.responseSize hj hy v K ∧
  2048000000*(meanWeight s (spatialValue (ν₀) U) * Cubic.Warm.amount (ν₀) U s) ≤ K

theorem kernel_supply (hw : ∀ᶠ u in 𝓝 w, s.Room u)
    (hj : j ≤ s.grid.k) (hy : y ∈ s.grid.arc j)
    (σ : ℝ) (X : Bloc)
    (hC : h.kernelFees hj hy (forward σ w.2.1.2.1 X) C) :
    h.sourceFees hj hy σ X C := by
  obtain ⟨hb,hr,hk⟩ := hC
  exact ⟨hb,hr,residual_stencil (h.form_line hw hj hy _)
    (matrixCube_of_upper h.data.symm h.data.cube) (h.form_bands hj hy σ X) hk⟩

end Room
end Gauge
end Critical.Shield.Method.Vary
