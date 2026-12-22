import Critical.TangentSlotNearSchedule
import Critical.TangentThermalPredefect
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance meterQuietWindowsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 900000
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


local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
local notation "table₀" => s.table d.fit d.small d.room
local notation "load₀" => d.physicalReadings
variable {g H : ℝ} {X : TangentV}


local notation "rtime" => (fun i => Real.log (rad i))
local notation "indices" => (fun i => Mesh.firstFace (Gauge.grid s) (rtime i))
local notation "history" => Room.records (h₀) (r₀)

open Cubic.Warm


open Tangent.Even
local notation "Op" => UnitTorusOperator


open Even.Pieces Room

/-- Local replacement estimates on the common quiet event. -/
structure QuietWindow (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    [StandardBorelSpace Ω] (S : Set (ℕ → Ω)) (X : (ℕ → Ω) → ℂ) (p : Ends)
    (N θ c d s A R₀ : ℝ) : Prop where
  long : ∀ R ≥ zone N d θ s, R < R₀ → 2*R ≤ dist p.1 p.2 →
    Capped ((ν₀).restrict S) 4 X (A * Cubic.Warm.loss N c d s R)
  diagonal : ∀ R ≥ zone N d θ s, R < R₀ →
    Capped ((twins W (Metric.closedBall p.1 R)).restrict (S ×ˢ S)) 4
      (fun z => X z.1 - X z.2) (A * Cubic.Warm.loss N c d s R/4)

def SilentTests (X : TangentV) {j : ℕ} (hj : j < endIndex) (g H c d' D₁ : ℝ) : Prop :=
  ∀ l, ∀ hl : l ∈ Set.Icc (indices j) (indices (j+1)), ∀ b, ∀ hx : b ∈ s.grid.arc l,
      b ∈ Set.Icc (rtime j) (rtime (j+1)) →
      let h₁ := hl.2.trans (s.scheduled d.fit d.small hj).bound
      ∀ p : Ends, dist p.1 p.2 ≤ D₁*A*Real.exp b →
        QuietWindow W ((h₀).safe l ∩ {z | Rest (h₀) (nearFace s N θ j) l p.1 (A^3*Real.exp b) z})
        (d.testedMark X (lagged hj) h₁ hx p)
        p N θ c d' (radiusTime b) (insertionRate N*g^2*H/(radiusTime b)^3/8) (D₁*A*Real.exp b)


end Board
end Gauge
end Critical.Shield.Method.Vary
