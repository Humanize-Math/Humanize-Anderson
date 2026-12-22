import PaperAlignment.PowerLensMildMotion
import PaperAlignment.EarlierLinearInterval
/-! Uniformity over bounded motion widths, with the actual short heat test throughout. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance briefRemoteDefFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 4500000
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
open Tangent.Match Even
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {k p : ℕ} {t H c : ℝ} {X : TangentV}


open Shot Even.Pieces
local notation "rad" => Tangent.Radii.radius N A θ

set_option Elab.async false

open Alarm.OffBall Room
def MildMotionRemote {τ : ℝ} (hτ : 0 < τ) (e : s.Shot t) (i k : ℕ) (X : TangentV) (H D α : ℝ) :=
  ∀ (u : PT) (m₀ R : ℝ), D*A ≤ m₀ → m₀*Real.exp t ≤ R →
  ∀ l ≤ endIndex,
  ∃ Y : (ℕ → Ω) → ℂ, Measurable[(OffBall.rawInfo W (testing R u.1)).space] Y ∧
    Bound ((ν₀).restrict ((h₀).safe (s.grid.firstFace t))) 128
      (fun z => d.shortAnnularEntry hτ e i k X u z - Y z)
      (2*(Real.exp (-α*m₀) * d.paperMajor X H l))


end Board
end Gauge
end Critical.Shield.Method.Vary
end