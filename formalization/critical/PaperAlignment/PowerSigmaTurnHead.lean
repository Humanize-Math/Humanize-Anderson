import PaperAlignment.PowerSigmaCold
import Critical.SpatialRestartOrbitTerminalTail

noncomputable section
namespace Critical.Shield.Method.Vary
variable [HeatRatio]
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcSpanTurnInstRatio : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 300000
set_option pp.deepTerms false
set_option Elab.async false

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
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Tangent.Origin TwoLoop.Physical

namespace Gauge


namespace Room
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "I" => Grid 4
variable (h : s.Room w)
open Outer.Modulation
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2

local notation "ν₁" => Seed.product P

open RealAxis.HeatSymbol Outer Outer.Residual
open Alarm.OffBall.Collar

open Alarm.OffBall

open Alarm.OffBall.Source
open Tangent.Even
variable {rates : Contact.Rates} {e : TailRange}


open Scan


def TurnRatio (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R C A : ℝ) : Prop :=
  ∀ {s : Gauge W φ m B A} {x : State} (h : s.Room (-A,x,0)) {j : ℕ} {y : ℝ},
    Trajectory.Body.Safe β J A x → Through (s.sample x) P (-β*A) R →
    ∀ (hj : j < s.grid.k) (hy : y ∈ s.grid.arc j), s.grid.logPoint 0 ≤ y-Real.log thermalSpan/2 → y < -β*A →
    ∀ l : ℕ, 0 < l → ∀ p : UnitTorus × UnitTorus,
      Bound ν₀ l (fun z => physicalHeatSmoothedKernel (Board.Green.ratioCold (h.contact hj.le hy))
        ((h.contact hj.le hy).field z) p)
        (Arc.weight (Real.exp y) p.1 p.2*(C*Arc.Scale.price A l/(Real.exp y)^6))


private theorem tube_ratio {a : Contact (ℕ → Ω) β} {l : ℕ} {S : ℝ} {p : UnitTorus × UnitTorus} {R : ℝ}
    (hu : 0 < S*heatRatio) (he : a.S = S)
    (hB : Bound ν₀ l (fun z => physicalHeatSmoothedKernel hu (a.field z) p) R) :
    Bound ν₀ l (fun z => physicalHeatSmoothedKernel (Board.Green.ratioCold a) (a.field z) p) R := by
  subst S
  exact hB


private theorem turn_begin (s : Gauge W φ m B A) (x : State)
    (ht : s.grid.logPoint 0 ≤ y-Real.log thermalSpan/2) :
    (s.sample x).r.logPoint 0 ≤ y-Real.log thermalSpan/2 := by
  rw [Mesh.logPoint,Nat.zero_min] at ht ⊢
  exact ht


end Room
end Gauge
end Critical.Shield.Method.Vary
end
