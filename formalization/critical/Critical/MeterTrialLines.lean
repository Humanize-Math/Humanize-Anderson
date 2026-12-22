import Critical.TransitSlotTests

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance meterTrialLinesFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2400000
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
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData


open Tangent.Match

open TwoLoop.Return.Difference
open scoped ENNReal
local notation "PT" => UnitTorus × UnitTorus

def TrialLines (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N C θ M : ℝ)
    (n r : ℕ) (c F : ℝ) : Prop :=
  ∀ {A : ℝ} {w : Input} {s : Gauge W φ m B A} (d : Board s w N θ M),
    ∀ {i : ℕ}, ActiveCenter W φ m B J R N i w → ⌊A⌋₊ = i → A = max N (i:ℝ) →
    w ∈ Plate β J A → Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R) →
    d.good = d.room.self_of_nhds.safe (level s N θ (Tangent.Radii.count N A θ)) →
    ∀ (h : Regime C N θ) (hg : 0 < w.2.1.2.1) (hq : w.2.1.2.1^2*N ≤ 64),
    ∀ {a b : ℝ}, |a| ≤ N → |b| ≤ (2+C)*(w.2.1.2.1^2)^2 →
      |a| ≤ 2*C*(Tangent.Radii.amplitude N A θ (-w.1) w.2.1.2.1)^2 →
      d.SlotTrials n r h hg hq a b c F

end Board
end Gauge
end Critical.Shield.Method.Vary
