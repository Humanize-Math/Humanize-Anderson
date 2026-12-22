import PaperAlignment.ShapeSolveAgenda
import Critical.AnnulusFreeBinding

/-! The two random rows of the final annular projection, based on the
physical shape walk. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance shapeMovedBindingOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance movedBindingSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance movedBindingBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

def rowValue (hj : j < endIndex) (X : Bloc) (t : UnitTorus) (i : C₁) :=
  (shapeMotion board (k:=j+1) hj X).perturb.localY t (board.rowTag hj i)

def rowGradient (hj : j < endIndex) (X : Bloc) (t : UnitTorus) (i : C₁) :=
  (shapeMotion board (k:=j+1) hj X).perturb.primitive t (board.rowTag hj i)

theorem rowTerm (hj : j < endIndex) (X : Bloc)
    (t : UnitTorus) (i : C₁) (u : Step (L₁)) :
    ∀ᵐ z ∂ν₀, (shapeMotion board (k:=j+1) hj X).perturb.term t
      (FreeSum.finalLink (lag) i u) z = (-(((2:ℝ)*L₁)^4)⁻¹ / board.rowDen hj) •
      (rowValue board hj X t i z • board.rowBasis hj t (i+FreeSum.offset (board.slice_order hj) u) -
        board.rowNoise hj t (i+FreeSum.offset (board.slice_order hj) u) z • rowGradient board hj X t i z) := by
  let p := FreeSum.finalLink (lag) i u
  let v := shapeMotion board (k:=j+1) hj X
  let r := board.rowTag hj i
  let S := (board.pairs (k:=j+1) hj).stencil (endLevel)
  let Y := v.measures.realize W S
  have he : S.h p.2 t = board.rowBasis hj t (i+FreeSum.offset (board.slice_order hj) u) := by
    change Tangent.Cylindrical.Local.test (endLevel) (FreeSum.tile t i + FreeSum.displacement
      (ord) u) (ord:ℝ)⁻¹ =
      Tangent.Cylindrical.Local.test (endLevel)
        (FreeSum.tile t (i + FreeSum.offset (board.slice_order hj) u)) (ord:ℝ)⁻¹
    letI := board.slice_pos hj
    rw [FreeSum.tile_offset]
  have hy : Y.Y p.1 t =ᵐ[ν₀] Y.Y r t :=
    (Y.local_test p.1 t).trans (Y.local_test r t).symm
  have hp : Y.U p.1 t =ᵐ[ν₀] Y.U r t :=
    (Y.identity p.1 t).trans (Y.identity r t).symm
  filter_upwards [hy,hp] with z hz hu
  change (-(((2:ℝ)*L₁)^4)⁻¹ / board.rowDen hj) •
    (Y.Y p.1 t z • S.h p.2 t - scalarSample W (S.h p.2 t) z • Y.U p.1 t z) = _
  rw [hz,hu,he]
  rfl

theorem slice_formula (hj : j < endIndex) (X : Bloc) :
    ∀ᵐ z ∂ν₀, ∀ᵐ t ∂(volume : Measure UnitTorus),
      (∑ p ∈ board.batch (k:=j+1) hj j, (shapeMotion board (k:=j+1) hj X).perturb.term t p z) =
      FreeSum.whirl (board.slice_order hj)
        (rowValue board hj X t) (board.rowNoise hj t) (board.rowBasis hj t)
        (rowGradient board hj X t) (board.rowDen hj) z := by
  let v := shapeMotion board (k:=j+1) hj X
  let S := (board.pairs (k:=j+1) hj).stencil (endLevel)
  let Y := v.measures.realize W S
  have hv := measured_term W v.measures S
  exact FreeSum.final_sum (μ:=ν₀) (j:=j) (L:=L₁) (E:=D₀) (lag) (board.slice_order hj)
    (board.rowDen hj) (rowValue board hj X) (board.rowNoise hj) (board.rowBasis hj)
    (rowGradient board hj X) v.perturb.term
    (fun i u => hv (FreeSum.finalLink (lag) i u))
    (fun i => Y.tested (board.rowTag hj i))
    (fun i => scalarSample_measurable W (S.measured (board.rowTag hj i)))
    (fun i => (S.measured (board.rowTag hj i)).comp_measurable measurable_fst)
    (fun i => Y.moved (board.rowTag hj i)) (rowTerm board hj X)


def twist (hj : j < endIndex) (X : Bloc) (z : ℕ → Ω) (t : UnitTorus) :=
  FreeSum.whirl (board.slice_order hj)
    (rowValue board hj X t) (board.rowNoise hj t) (board.rowBasis hj t)
    (rowGradient board hj X t) (board.rowDen hj) z


end Move
end ShapeGauges
end Critical.Shield.Method.Vary
end