import Critical.AnnulusFreeConcrete
import Critical.AnnulusFreeRead

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusFreePointInsideFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000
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

local instance annulusFreePointInsideSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annulusFreePointInsideBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical


open Metric

open Even FreeSum

local notation "ℓ₀" => M*Real.log N




omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem localRead_inside (hj : j < endIndex) (t : UnitTorus) (i : C₁)
    {r : ℝ} (hw : 16*(M*Real.log N)/(ord:ℝ) ≤ r) :
    d.localRead hj t i ≤ (OffBall.regions W).completed.info (closedBall (FreeSum.tile t i) r) := by
  let S := (d.pairs (k:=j+1) hj).stencil (endLevel)
  suffices hu : ∀ u l, Supported (S.region (d.rowTag hj i) t u l) (closedBall (FreeSum.tile t i) r) by
    obtain ⟨V,hV,he⟩ := Raw.projected_tape W ((h₀).channels (endLevel)) _ hu
    exact ((OffBall.regions W).version hV he.symm).comap_le
  intro u l
  let P' := d.pairs (k:=j+1) hj
  let p := d.rowTag hj i
  have hh := (tube (endLevel) (P'.level p) (P'.center p t) (P'.radius p)).mem.mp
    (Window.include_mem (tube_open (endLevel) _ _ (P'.width p)) u) l
  filter_upwards [hh] with z hz
  intro he
  apply hz
  simp only [tube]
  split
  · exact fun hz => he (closedBall_subset_closedBall hw (ball_subset_closedBall hz))
  simp

end Board
end Gauge
end Critical.Shield.Method.Vary
