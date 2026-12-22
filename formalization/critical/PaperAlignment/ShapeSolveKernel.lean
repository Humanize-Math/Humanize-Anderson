import PaperAlignment.ShapeSolvePatch
import PaperAlignment.ShapeSolveMeasured
import Critical.AnnulusFreeChecks

/-! Free displacement and the two Green columns for the physical shape sensor. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance solveKernelOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ENNReal ScoreNoise
local notation "restart₀" => installed_pair board.room board.fit board.small
  (upperValue board) (oldValue board)
local notation "μ₀" => Sensor.law (d₀) (j+1)
local notation "PT" => UnitTorus × UnitTorus
local notation "site" => shapeCell board.room board.fit board.small

omit [StandardBorelSpace Ω] [Nonempty Ω] in
include board in
theorem shape_grid_range (hj : j < endIndex) :
    4*annulus N τ ≤ Tangent.Radii.order N A τ j :=
  (board.grids (k:=j+1) hj).cells ⟨j,Nat.lt_succ_self j⟩

omit [StandardBorelSpace Ω] [Nonempty Ω] in
include board in
theorem shape_grid_positive (hj : j < endIndex) :
    NeZero (Tangent.Radii.order N A τ j) :=
  ⟨(lt_of_lt_of_le (Nat.mul_pos (by decide : (0:ℕ)<4)
    (board.grids (k:=j+1) hj).annulus) (shape_grid_range board hj)).ne'⟩

def FreeRep (hj : j < endIndex) (X : Bloc) (g H K : ℝ) : Prop :=
  ∀ x : PT, letI := shape_grid_positive board hj
    FreeSum.Represents (OffBall.regions W) N τ K ((d₀).rows.D j X) g ((d₀).rows.b j X)
      (Sensor.reserve N H) (shape_grid_range board hj) ((restart₀ hj X).moved x)
      ((stageRoom).safe (indices (j+1)))

def ColumnRep (hj : j < endIndex) (X : Bloc) (H : ℝ) : Prop :=
  let a := site (j+1)
  let b := site j
  ∀ hs : 2*b.S ≤ a.S,
    GreenSum.Limits a b hs (Reading.releasedDifference a b hs) a.field
      (restart₀ hj X).past (μ₀) N H

set_option Elab.async false
variable {board} {K : ℝ}

theorem price_free_rep {hj : j < Tangent.Radii.count N A τ} (hu : FreeRep board hj X g H K) (hg : 0 < g)
    (hr : Board.FreeRoom N τ K) (x : UnitTorus × UnitTorus) :
    eLpNorm ((installed_pair board.room board.fit board.small (upperValue board) (oldValue board) hj X).moved x) 128 ((shapeSensor board.room board.fit board.small (upperValue board)).law (j+1)) ≤
      ENNReal.ofReal ((shapeSensor board.room board.fit board.small (upperValue board)).transport X j g + Sensor.reserve N H) := by
  letI := shape_grid_positive board hj
  have he : ((shapeSensor board.room board.fit board.small (upperValue board)).law (j+1)) = (ν₀).restrict ((stageRoom).safe (indices (j+1))) := by
    change (ν₀).restrict ((stageRoom).safe (indices (min (j+1) (endIndex)))) = _
    rw [min_eq_left (show j+1 ≤ endIndex from hj)]
  rw [he]
  exact (hu x).bill (hr (shape_grid_range board hj)) hg
    (fun k y => move_lower (Nat.pos_of_ne_zero (NeZero.ne _)) (shape_grid_range board hj) k y)

theorem price_column_rep {hj : j < Tangent.Radii.count N A τ} (u : ColumnRep board hj X H)
    (hp : GreenSum.Room N τ (GreenSum.roomCost β)) (hm : 0 ≤ H) (x : UnitTorus × UnitTorus) :
    eLpNorm ((installed_pair board.room board.fit board.small (upperValue board) (oldValue board) hj X).drift x) 128 ((shapeSensor board.room board.fit board.small (upperValue board)).law (j+1)) ≤ ENNReal.ofReal (Sensor.reserve N H) := by
  let a := site (j+1)
  let b := site j
  obtain ⟨hl,hu⟩ := board.fit.ratio hj
  have he : 2*b.S ≤ a.S ∧ a.S/b.S ≤ GreenSum.fee N := by
    unfold a b
    rw [shapeCell_scale _ _ _ (show j+1 ≤ endIndex from hj),shapeCell_scale _ _ _ hj.le]
    exact hp.place (board.fit.pos hj.le) hl hu
  have hs : a.S ≤ 1 :=
    (shapeCell_scale board.room board.fit board.small (show j+1 ≤ endIndex from hj)).trans_le
      ((shapeSensor board.room board.fit board.small (upperValue board)).short _ hj)
  exact Reading.drift_bill a b he.1 (installed_pair board.room board.fit board.small (upperValue board) (oldValue board) hj X).past hp hm hs he.2 (u he.1) x

#print axioms price_free_rep
#print axioms price_column_rep

end ShapeGauges
end Critical.Shield.Method.Vary
end
