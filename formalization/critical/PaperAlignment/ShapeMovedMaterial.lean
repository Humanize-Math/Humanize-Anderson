import PaperAlignment.ShapeMovedProjected
import PaperAlignment.ShapeMovedTravel

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance shapeMovedMaterialOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 620000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier}
  {β N B : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body


namespace ShapeGauges
open MeanPath VaryMatrix Gauge
local notation "Input" => ℝ × State × State
local notation "Shape" => Set.Icc (0:ℝ) 1
variable {A : ℝ} {w u : Input} {j : ℕ}
  {F : ShapeGauges W φ ψ m B A} {r₀ r₁ : Shape} {rₐ rᵦ : ℕ → Shape}
  {a b : ℕ → Input} {θ : ℕ → ℝ} {v : Input}

open Tangent Gauge.Shot
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)
variable {y : ℝ} (p : (F.pinned r₀).Shot y)

local notation "k₀" => F.grid.firstFace y
local notation "Op" => UnitTorusOperator
variable (h : (F.pinned r₀).Room w) (hw : ∀ᶠ u in 𝓝 w, (F.pinned r₀).Room u)
local notation "c₀" => h.contact p.bound p.arc
local notation "E₀" => h.safe (k₀)

open Lifts (MatrixData)
local notation "Bloc" => Tangent.Match.Velocity MatrixData
local notation "I" => Grid 4



variable {σ g H M R : ℝ} {X : Bloc}

open Tangent.Match.ShapeSolve Tangent.Radii
variable {τ c : ℝ} {board₀ : Sensor ν₀ N A τ}
local notation "rad" => Tangent.Radii.radius N A τ
local notation "endIndex" => Tangent.Radii.count N A τ
local notation "rtime" => (fun i => Real.log (rad i))
local notation "indices" => (fun i => F.grid.firstFace (rtime i))
local notation "history" => shapeRecords h (rad 0) X

open Cubic.Warm
open Board (Reachable ReadySwitch)
variable {C M' J R' : ℝ} (board : Board (F.pinned r₀) w N τ M)
local notation "stage" => (F.pinned r₀)
local notation "stageRoom" => board.room.self_of_nhds



variable [StandardBorelSpace Ω] [Nonempty Ω]
attribute [local instance] Room.dual

open Match.ShapeSolve
open Board (PointRoom)
open Tangent.Match
local notation "d₀" => shapeSensor board.room board.fit board.small (upperValue board)
local notation "j₀" => F.grid.firstFace (-Critical.Budget.a*A)


namespace Move
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ENNReal ScoreNoise ContinuousMap
open Board
open Tangent.Even Even.Pieces
variable {k i : ℕ} {K : ℝ}
local notation "endLevel" => Seed.Mesh.firstFace (Gauge.grid (F.pinned r₀)) (-Critical.Budget.a*A)
local notation "D₀" => Directions (endLevel+1)
local notation "ord" => Tangent.Radii.order N A τ j
local notation "lag" => lattice N A τ (j+1)
local notation "L₁" => annulus N τ
local notation "C₁" => FreeSum.Cell (ord)
local notation "PT" => UnitTorus × UnitTorus
local notation "rₓ" => Tangent.Radii.radius N A τ 0
local notation "restart₀" => installed_pair board.room board.fit board.small
  (upperValue board) (oldValue board)
local notation "μ₀" => Sensor.law (d₀) (j+1)
local notation "site" => shapeCell board.room board.fit board.small
local instance movedMaterialSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance movedMaterialBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open FreeSum
local notation "c₁" => 256*(1+|M|)
def MaterialRows (X : Bloc) (j : ℕ) (g H : ℝ) : Prop :=
  ∀ (hp : GreenSum.Room N τ (GreenSum.roomCost β)) (hj : j < endIndex),
    letI := board.slice_pos hj
    let v := board.exactView hj hp
    ∀ᵐ t ∂(volume : Measure UnitTorus),
      ∀ H₁ : Set (ℕ → Ω), MeasurableSet H₁ → (∀ᵐ z ∂ν₀, z ∈ H₁) →
      let bY := fun i z => (-normalization A (rₓ) w.2.1.2.1 X) * rowValue board hj X t i z
      let bp := fun i z => (-normalization A (rₓ) w.2.1.2.1 X) • rowGradient board hj X t i z
      let bD := board.cellScreen hj t H₁ (c₁*Real.log N/(Tangent.Radii.order N A τ j : ℝ)) (localCap N τ/8*g)
      ∀ b : Response (ν₀) (Tangent.Radii.order N A τ j) (D₀),
        b.Y = bY → b.primitive = bp → b.basis = board.rowBasis hj t → b.D = bD →
        ∃ f : Fitted (OffBall.regions W) H₁ t (c₁)
          ((d₀).rows.D j X + Sensor.reserve N H/2) g (board.rowDen hj)
          ((Sensor.reserve N H/2)/(2+4*v.envelope)) (localCap N τ) H (board.slice_order hj)
          v (board.rowNoise hj t) b (readRoot board hj.le X) (board.rowTest hj.le)
          ((stageRoom).safe (level (stage) N τ (j+1))) (board.rowBackground hj.le)
          (rowDirection board hj.le X), f.ℓ = M*Real.log N

variable {board}
theorem MaterialRows.projected (h : MaterialRows board X j g H)
    (hm : MovingProbes m) (hs : board.Preserved)
    (hc : 0 ≤ localCap N τ) (hg : 0 ≤ g) : ProjectedRows board X j g H := by
  intro hp hj
  letI := board.slice_pos hj
  filter_upwards [h hp hj] with t ht
  intro H₁ h₁ hh
  let b := paidResponse board hm board.physical_rates hs hj X t h₁ hh
    (c₁*Real.log N/(ord:ℝ)) (show 0 ≤ localCap N τ/8*g by positivity)
  exact ⟨b,rfl,rfl,rfl,ht H₁ h₁ hh b rfl rfl rfl rfl⟩



end Move
end ShapeGauges
end Critical.Shield.Method.Vary
end