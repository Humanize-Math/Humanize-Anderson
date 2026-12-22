import PaperAlignment.ShapeMovedCurrent
import PaperAlignment.ShapeSolveReport
import Critical.AnnulusFreeRepresentative

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance shapeMovedRootOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance movedRootSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance movedRootBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical


def rowRoot (j : ℕ) (X : Bloc) (z : ℕ → Ω) :=
  physicalRow board (upperValue board) j X z - Reading.projected ((d₀).expected j X)

def remainingKernel (j : ℕ) (X : Bloc) (z : ℕ → Ω) :=
  physicalRow board (oldValue board) j X z - Reading.projected ((d₀).expected j X)

theorem root_ae_strong (hj : j ≤ endIndex) (X : Bloc) :
    AEStronglyMeasurable (rowRoot board j X) ((d₀).law j) :=
  (physicalRow_mem board hj hj X (upperValue_eq board hj X)).1.sub aestronglyMeasurable_const

def readRoot (hj : j ≤ endIndex) (X : Bloc) : (ℕ → Ω) → Op :=
  (root_ae_strong board hj X).mk (rowRoot board j X)

theorem readRoot_strong (hj : j ≤ endIndex) (X : Bloc) :
    StronglyMeasurable (readRoot board hj X) :=
  (root_ae_strong board hj X).stronglyMeasurable_mk

theorem readRoot_eq (hj : j < endIndex) (hr : Regime C N τ) (X : Bloc) :
    readRoot board hj.le X =ᵐ[μ₀] rowRoot board j X :=
  (root_ae_strong board hj.le X).ae_eq_mk.symm.filter_mono
    (ae_mono (physical_law_le board hj hr))

theorem moved_site (hj : j ≤ endIndex) :
    (site j) = board.site hj := by
  simp only [shapeCell,min_eq_left hj]
  rfl

theorem free_row_difference (hj : j < endIndex) (X : Bloc) (z : ℕ → Ω) :
    physicalRow board (oldValue board) j X z - physicalRow board (upperValue board) j X z =
      rowArm (board.site hj.le) z
        (fedValue board hj.le X (indices j) z - fedValue board (k:=j+1) hj X (indices j) z) := by
  simp only [physicalRow,min_eq_left hj.le,oldValue_eq board hj X,upperValue_eq board hj.le X]
  let a := board.site hj.le
  let v := (directionAt (rₓ) w.2.1.2.1 X).2.1
  let V := inputJet (stageRoom) (rₓ) X (indices j) z
  let T := fedValue board (k:=j+1) hj X (indices j) z
  let U := fedValue board hj.le X (indices j) z
  change Shot.sandwich a z v (V+T) - Shot.sandwich a z v (V+U) =
    (((a.base^2)⁻¹:ℝ):ℂ) • (a.G z * ((U-T)*a.G z))
  rw [Shot.sandwich,Shot.sandwich,← smul_sub,← mul_sub,add_sub_add_left_eq_sub,
    ← sub_mul,add_sub_add_left_eq_sub,Complex.ofReal_neg,neg_smul,← smul_neg,
    ← mul_neg,← neg_mul,neg_sub]

theorem current_integral (hj : j < endIndex) (X : Bloc) :
    ∀ᵐ z ∂ν₀, remainingKernel board j X z =
      rowRoot board j X z + ∫ t, board.rowTest hj.le z (stepDirection board hj X z t) := by
  filter_upwards [increment board hj X,direction_integrable board hj X] with z hz hi
  have he := free_row_difference board hj X z
  rw [hz] at he
  rw [(board.rowTest hj.le z).integral_comp_comm hi]
  change _ = _ + rowArm (board.site hj.le) z (board.freeRowRate (indices j) z _)
  rw [← he,rowRoot,remainingKernel]
  abel

end Move
end ShapeGauges
end Critical.Shield.Method.Vary
end