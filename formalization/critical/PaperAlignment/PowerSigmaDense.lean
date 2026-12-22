import PaperAlignment.PowerSigmaNoise
import Critical.TangentFlowPulseTape
import Critical.SpatialRestartMacroCore
import Critical.BornHistory

/-! A single exceptional set for all balls. On its complement, agreement
of the unsmoothed noise on a ball implies agreement of the regularized
tape on a smaller ball whenever the ball contains the probes' supports. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance sigmaReadDenseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 350000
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
local notation "e" => torusOperatorMode 1
local notation "ν₁" => Seed.product P

open RealAxis.HeatSymbol Outer Outer.Residual
open Alarm.OffBall.Collar

open Alarm.OffBall
open Metric TopologicalSpace

theorem almost_reads (h : s.Room w) (hj : j < s.grid.k) (x : UnitTorus) :
    ∃ G : Set (ℕ → Ω), (ν₀) Gᶜ = 0 ∧
      ∀ z ∈ G, ∀ z' ∈ G, NoiseReads W z z' x (m.padding φ h.data.i s.grid j) →
        ∀ k : Fin (j+2), ((m.restoredTape W φ h.data.i s.grid j z) k x).re =
          ((m.restoredTape W φ h.data.i s.grid j z') k x).re := by
  let d := m.padding φ h.data.i s.grid j
  have hx : ∀ y ∈ ({x} : Set UnitTorus), closedBall y d ⊆ testing d x := by
    intro y hy
    rw [Set.mem_singleton_iff] at hy
    subst y
    exact Set.Subset.rfl
  obtain ⟨p,hp,he⟩ := raw_part W φ h.data.i m s.grid hj
    (isCompact_singleton (x:=x)) hx
  let T := m.restoredTape W φ h.data.i s.grid j
  let G := {z | p (rawRead W (testing d x) z) = parts {x} (T z)}
  refine ⟨G,?_,?_⟩
  · have hs : ∀ᵐ z ∂ν₀, z ∈ G := he
    exact ae_iff.mp hs
  intro z hz z' hz' hh k
  change p (rawRead W (testing d x) z) = parts {x} (T z) at hz
  change p (rawRead W (testing d x) z') = parts {x} (T z') at hz'
  have heq : parts {x} (T z) = parts {x} (T z') :=
    Eq.trans (Eq.symm hz) (Eq.trans (congrArg p hh.eq) hz')
  exact congrArg (fun u : RegionalNoiseSample {x} => u ⟨x,rfl⟩) (congrFun heq k)


end Room
end Gauge
end Critical.Shield.Method.Vary
end

