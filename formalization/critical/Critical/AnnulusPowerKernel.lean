import Critical.AnnulusPowerActual
import Critical.TangentDuoTwinSupply

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance boardOrdinaryKernelFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 760000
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
namespace Board
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "h₀" => d.room.self_of_nhds
local notation "rad" => Tangent.Radii.radius N A θ
local notation "i₀" => level s N θ j
local notation "D₄" => Real.exp (-256*((historyExponent m+65)*A))


open Alarm.OffBall Room
variable [StandardBorelSpace Ω] [Nonempty Ω]

/-- Terminal kernel controls from the common weighted moments. -/
theorem SensorSetup.terminal_kernel16 {u : ℝ} (h : SensorSetup W φ m B K u)
    (hB : 0 < B) (family : Alarm.Family m)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hβ : β ≤ 1/100000000) :
    Room.TerminalKernel W φ m B K := by
  obtain ⟨hc,hs⟩ := Room.power_inputs W φ m hB family
    (ζ₀:=plateDepth (frozenExponent q m.H K)) h.spatial_plus hT hh hδ hβ
  exact Room.terminal_kernel W φ m hB family K hs hc hT hh hδ hβ
    (sensor_jets W φ m B) ((le_max_right _ _).trans h.width) h.localized

end Board
end Gauge
end Critical.Shield.Method.Vary
