import PaperAlignment.ShapeMovedSubtract
import Critical.AnnulusFreeCurrent

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance shapeMovedCurrentOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local notation "e" => torusOperatorMode 1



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
local instance movedCurrentSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance movedCurrentBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

def stepDirection (hj : j < endIndex) (X : Bloc) (z : ℕ → Ω) (t : UnitTorus) :=
  (-normalization A (rₓ) w.2.1.2.1 X) • twist board hj X z t

theorem direction_integrable (hj : j < endIndex) (X : Bloc) :
    ∀ᵐ z ∂ν₀, Integrable (stepDirection board hj X z) volume := by
  filter_upwards [whirl_integrable board hj X] with z hz
  exact hz.smul (-normalization A (rₓ) w.2.1.2.1 X)

theorem increment (hj : j < endIndex) (X : Bloc) :
    ∀ᵐ z ∂ν₀, ∀ l, fedValue board hj.le X l z - fedValue board (k:=j+1) hj X l z =
      board.freeRowRate l z (∫ t, stepDirection board hj X z t) := by
  filter_upwards [whirl_average board hj X] with z hz
  intro l
  let T := board.freeRowRate l z
  change (normalization A (rₓ) w.2.1.2.1 X) • T ((shapeMotion board hj.le X).perturb.average volume z) -
    (normalization A (rₓ) w.2.1.2.1 X) • T ((shapeMotion board (k:=j+1) hj X).perturb.average volume z) =
    T (∫ t, (-normalization A (rₓ) w.2.1.2.1 X) • twist board hj X z t)
  rw [← smul_sub,← map_sub,← neg_sub,hz,integral_smul,map_smul,map_neg,neg_smul,smul_neg]

theorem U_integral (hj : j < endIndex) (X : Bloc) :
    ∀ᵐ z ∂ν₀, ∀ l, fedValue board hj.le X l z - fedValue board (k:=j+1) hj X l z =
      ∫ t, board.freeRowRate l z (stepDirection board hj X z t) := by
  filter_upwards [increment board hj X,direction_integrable board hj X] with z hz hi
  intro l
  exact (hz l).trans ((board.freeRowRate l z).integral_comp_comm hi).symm


end Move
end ShapeGauges
end Critical.Shield.Method.Vary
end