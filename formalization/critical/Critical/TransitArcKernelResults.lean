import Critical.TransitArcPinRest
import Critical.TransitArcPinCombined
import Critical.TransitArcLegTests

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance arcLegMeansSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local notation "I" => Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M : ℝ}


open Trajectory.FirstContact.Outer.Modulation Trajectory.Body
variable {L : Coordinates.Kinetic} {k : I}

open TwoLoop.Return.Difference
variable {i j : Fin 4} {R T U : Op} {w C A B p q : ℝ} {e : E₀}

local notation "modShift" => Trajectory.FirstContact.Outer.Modulation.shift
local notation "mode" => torusOperatorMode 1

variable {μ : Measure Ω} {κ δ : ℝ}
open Trajectory.FirstContact.Outer.Residual


variable {P : Ω → Op} {H N : ℝ} {D : Ω → ℝ}

open Shield.Alarm.Mass ProbabilityTheory
variable [IsProbabilityMeasure μ] {G : Ω → Op} {X Y : Ω → ℝ}
  {σ ρ : ℝ}

variable {b : ℝ → Modes.Sample Ω} {U : ℝ → Coordinates.Kinetic} {r β W ξ : ℝ}


structure KernelMeans (μ : Measure Ω) (b : ℝ → Modes.Sample Ω) (t : ℝ)
    (U : ℝ → Coordinates.Kinetic) (r : ℝ) (a : Coordinates.Kinetic) (W A N : ℝ) : Prop where
  mean : ∀ i j, |cosine (Meter.mean μ (residual (b r) t (U r) a)) i j| ≤ A/4
  marked : ∀ i j, |cosine (Meter.mean μ (residualMark b t U a r)) i j| ≤ A*(W/N)/2

end Critical.LinearFlow.Meter

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcKernelUseInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)


namespace Shot

variable {g : Gauge W φ m B A} {U : (ℕ → Ω) → Operator}



open Lens.Annular LinearFlow.Meter Tangent.Cylindrical


variable {b : Modes.Sample (ℕ → Ω)} {x L₀ : Coordinates.Kinetic} {t u : ℝ}
variable {ξ σ : ℝ} {Y : (ℕ → Ω) → Operator}


variable {S : ℝ → Modes.Sample (ℕ → Ω)} {T : ℝ → Coordinates.Kinetic} {r H E : ℝ}

theorem KernelTests.pin (k : KernelTests g b t x L₀ Y N ξ σ) (hv : StronglyMeasurable b.V) :
    PinBounds ν₀ b t x Y N ξ σ :=
  Or.inr fun _ hu _ h ht hn hσ => k.charges hv h hu ht hσ hn

theorem KernelTests.end_tests (k : KernelTests g (S r) t x L₀ Y N ξ σ)
    (h : LinearFlow.Meter.Safe (S r) t x K) (ht : t ≤ 1) (hn : 0 < N)
    (hm : KernelMeans ν₀ S t T r x H E N) :
    RestMoments ν₀ S t T r x L₀ H E N β ξ :=
  ⟨hm.mean,hm.marked,Or.inr (Or.inr (k.terminal h ht hn))⟩

end Shot
end Gauge
end Critical.Shield.Method.Vary
