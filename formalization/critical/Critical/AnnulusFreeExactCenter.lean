import Critical.AnnulusFreeAllRows
import Critical.AnnulusFreeCellForm
import Critical.AnnulusFreeRecenter

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularWhirlFairFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open scoped ENNReal



local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus


variable {k : ℕ}


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)




open Even.Pieces
local notation "D₀" => Directions (endLevel+1)
local notation "ord" => Tangent.Radii.order N A θ j
local notation "lag" => lattice N A θ (j+1)
local notation "L₁" => annulus N θ
local notation "C₁" => FreeSum.Cell (ord)

local instance annularWhirlFairSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annularWhirlFairBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical


open Metric

open Even FreeSum

local notation "ℓ₀" => M*Real.log N


theorem row_direction_at (hj : j ≤ endIndex) (X : TangentV) (z : ℕ → Ω)
    (hz : z ∈ (h₀).safe (level s N θ j)) :
    d.rowDirection hj X z = d.current hj hj X z - d.seedEntry hj X := by
  let p := s.scheduled d.fit d.small hj
  let V := p.forwardMap (h₀) (r₀) z X
  let G := rowArm (d.site hj) z (d.U hj X (level s N θ j) z)
  have he : d.current hj hj X z = V + G := rfl
  rw [rowDirection,Set.indicator_of_mem hz,he]
  change V-d.seedEntry hj X+G = V+G-d.seedEntry hj X
  abel

def cellProbe (hj : j < endIndex) (t : UnitTorus) (i : C₁) : Op →L[ℝ] ℝ :=
  (s.scheduled d.fit d.small hj.le).cellForm (h₀)
    (under ((d.radius_upper hj.le).trans (by linarith only [s.pos])))
    (d.fit.pos hj.le) (ℓ₀) (tile t i)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem cellProbe_apply (hj : j < endIndex) (hp : GreenSum.Room N θ (GreenSum.roomCost β))
    (t : UnitTorus) (i : C₁) (T : Op) :
    d.cellProbe hj t i T = (d.exactView hj hp).cellMean (ℓ₀) t T i :=
  (d.cube_location hj hp (ℓ₀) t T i).symm

def centeringShift (hj : j < endIndex) (X : TangentV) :=
  (∫ b, d.current hj.le hj.le X b ∂ν₀) - d.seedEntry hj.le X

def projectedShift (hj : j ≤ endIndex) (X : TangentV) :=
  d.seedEntry hj X - Reading.projected (d.seedEntry hj X)

def centeredMeasurement (hj : j < endIndex) (X : TangentV) (t : UnitTorus) (i : C₁)
    (z : ℕ → Ω) := d.cellProbe hj t i (d.rowDirection hj.le X z)

theorem centered_on_good (hj : j < endIndex) (X : TangentV) (t : UnitTorus) (i : C₁)
    (z : ℕ → Ω) (hz : z ∈ d.good) :
    d.centeredMeasurement hj X t i z - d.reading hj X (tile t i) z =
      d.cellProbe hj t i (d.centeringShift hj X) := by
  have he : d.reading hj X (tile t i) z = d.cellProbe hj t i
      (d.current hj.le hj.le X z - ∫ b, d.current hj.le hj.le X b ∂ν₀) := rfl
  rw [he,centeredMeasurement,d.row_direction_at hj.le X z (d.safe j hj hz),centeringShift,
    map_sub,map_sub,map_sub]
  abel

theorem root_on_safe (hj : j < endIndex) (X : TangentV) (t : UnitTorus) (i : C₁)
    (z : ℕ → Ω) (hz : z ∈ (h₀).safe (level s N θ j)) :
    d.cellProbe hj t i (d.rowRoot hj.le X z) =
      d.centeredMeasurement hj X t i z + d.cellProbe hj t i (d.projectedShift hj.le X) := by
  rw [centeredMeasurement,d.row_direction_at hj.le X z hz,rowRoot,projectedShift,
    map_sub,map_sub,map_sub]
  abel

end Board
end Gauge
end Critical.Shield.Method.Vary
