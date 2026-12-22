import Critical.TransitFlatEdge
import Critical.StripRightSlope
import Critical.TransitLevelFree
import Critical.TransitArcJetMotion

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance boardJumpLaw : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance boardJumpLawTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

variable {v : Input} {σ ρ κ τ : ℝ}

open Outer.Residual
variable {E : Set (ℕ → Ω)}

open scoped ComplexConjugate

local notation "Bloc" => Tangent.Match.Velocity MatrixData
local notation "I" => Grid 4
local notation "e" => torusOperatorMode 1


variable [StandardBorelSpace Ω] [Nonempty Ω]

def JumpSlopeLaw (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B A : ℝ) : Prop :=
  ∀ {s : Gauge W φ m B A} {x : State} {R u J H t σ r₀ : ℝ} {j : ℕ}
    (h : s.Room (-A,x,0)) (X : Bloc) (f : ℝ → State),
    MeanPath.Interior (s.sample x) P R u → Trajectory.Body.Safe β J A x →
    s.FreeLevel x → (ν₀).real (h.safe s.grid.k)ᶜ ≤ Real.exp (-(crudePrice m+2)*A) →
    ‖x.2.1‖ ≤ 1 → 0 < H → H ≤ A*σ →
    48*(1024/β^2)*‖Trajectory.Body.kinetic (forward r₀ x.2.1 X).2.1‖ ≤ σ →
    ‖forward r₀ x.2.1 X‖ ≤ Real.exp (4*A)*H →
    f t = x → HasDerivAt (fun s => (-A,f s,(0:State))) (-(forward r₀ x.2.1 X)) t →
    ∀ (hj : j < s.grid.k), s.grid.logPoint (j+1) = -β*A →
    h.RawSwitch hj (forward r₀ x.2.1 X) H (β/100) 0 →
    Trajectory.RightSlope (fun r => s.jumpAt j (f r)) t ((σ/3)/2)

end Gauge
end Critical.Shield.Method.Vary
