import PaperAlignment.PowerLensRestart
import PaperAlignment.EarlierNearMerge
/-! Raw two-sample comparison outside the union of the two one-sample exceptional sets. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance briefMotionTwinDefFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 920000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M : ℝ} {w : Input} {s : Gauge W φ m B A}
open Tangent
namespace Gauge
open VaryMatrix
open scoped ContinuousMap
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)
namespace Board
variable {θ C : ℝ} {i j k l n f p : ℕ} (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
local notation "rad" => Tangent.Radii.radius N A θ
local notation "ind" => level s N θ
open Shot.Backheat Room Shot.Thermal

variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Even Even.Pieces


open Tangent.Match
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {σ : ℝ} (hσ : 0 < σ) {y : ℝ} (e : s.Shot y)



local notation "last" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "obs" => s.grid.firstFace y
local notation "obsA" => d.point e
local notation "obsR" => Real.exp y


variable {κ G Y m₀ D : ℝ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))}
local notation "dir" => Directions (last+1)
local notation "π₀" => coord (last+1)

variable {E : Set (ℕ → Ω)} {z : ℕ → Ω} {γ K₀ : ℝ}
open Alarm.OffBall Alarm.Selection

variable {v c ξ : ℝ} {F : Set (ℕ → Ω)}
set_option Elab.async false
def MildMotionTwin (E : Set (ℕ → Ω)) (γ K₀ : ℝ) :=
  ∀ (u : PT) (m₀ R : ℝ), 0 ≤ m₀ → dist u.1 u.2 ≤ m₀*obsR/8 →
    m₀*obsR + m.padding φ (h₀).data.i s.grid (obs) ≤ R →
    ∀ᵐ z ∂twins W (testing R u.1), z.1 ∈ E → z.2 ∈ E → ∀ t : dir,
      ‖Reading.shortJump (obsA) hσ z.1 ((h₀).jointRate (π₀) (obs) z.1 t) u -
        Reading.shortJump (obsA) hσ z.2 ((h₀).jointRate (π₀) (obs) z.2 t) u‖ ≤
        w.2.1.2.1*N^(1:ℝ) * ‖t‖ * Real.exp (-(motionGap γ K₀ A m₀))




end Board
end Gauge
end Critical.Shield.Method.Vary
end