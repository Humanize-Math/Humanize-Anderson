import Critical.TransitSparseOuter

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitSparseApplyFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical


open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}


open Trajectory (direction)
end Gauge


open Lifts (MatrixData)
open Trajectory (activeStrip stateBox)
open Tangent Tangent.Match Tangent.Radii
open Tangent.Cylindrical.Local.Lattice

variable [StandardBorelSpace Ω] [Nonempty Ω]
variable {C θ : ℝ}

theorem Gauge.Board.direct {A : ℝ} (s : Gauge W φ m B A) (w : Input)
    (f : ℕ) (len : ℕ → ℕ) : Gauge.Board.AllDirect s w f len := by
  intro v
  refine ⟨?_,?_,?_⟩
  · intro y p h ht
    exact ⟨_,le_rfl,Or.inr ht⟩
  · intro t y p h ht
    exact ⟨_,le_rfl,Or.inr ht⟩
  intro t y p h ht
  exact ⟨_,le_rfl,Or.inr ht⟩

/-- All four observation rays use one physical Gaussian displacement, taken
from a common board at a radius in the prescribed exponential interval. -/
theorem flights_of_cells (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B C : ℝ) (hC : 1 ≤ C)
    (R : ℝ) (hgauge : ∀ᶠ A in atTop, Nonempty (Gauge W φ m.half B A))
    (f : ℕ) (len : ℕ → ℕ) (hmv : MovingProbes m) :
    ∀ᶠ N in atTop, ∀ {J θ M : ℝ} {hu : β ≤ 1/100000000},
      θ ≤ 1/400000 →
      Gauge.FlightRates W φ m B J R N C → Gauge.SlopeReady W φ m B J R N C hu →
      OuterCellTests W φ m B J R N C θ M hu → FlightTests W φ m B J R N C θ M hu f len := by
  exact outer_cell_interface W φ m B C hC R hgauge f len hmv
    (fun s w => Gauge.Board.direct s w f len)

end Critical.Shield.Method.Vary
