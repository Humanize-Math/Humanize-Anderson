import PaperAlignment.ShapeMovedBinding

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance shapeMovedExtendOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance movedExtendSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance movedExtendBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

theorem prolong_rate (hi : i ≤ k) (hk : k ≤ endIndex) (X : Bloc) (t : UnitTorus)
    (p : Links N A τ i) :
    (shapeMotion board (hi.trans hk) X).perturb.term t p =ᵐ[ν₀]
      (shapeMotion board hk X).perturb.term t (extendLink hi p) := by
  let L := (stageRoom).channels (endLevel)
  let Y := scan (motionRows board X i) N τ i
  let Y' := scan (motionRows board X k) N τ k
  let q := extendLink hi p
  have he : Y.G p.1 t = Y'.G q.1 t := by
    change (motionRows board X i p.1.1.1).read (place p.1 t) =
      (motionRows board X k p.1.1.1).read (place p.1 t)
    rw [scan_kept board X p.1.1.1.isLt,scan_kept board X (p.1.1.1.isLt.trans_le hi)]
  exact Raw.Readings.equal_term W (Y.readings W L) ((board.pairs (hi.trans hk)).stencil (endLevel))
    (Y'.readings W L) ((board.pairs hk).stencil (endLevel)) t p q rfl rfl rfl rfl
    (congrArg (Raw.Scan.rebuild W L).average he)

theorem prefix_raw (hi : i ≤ k) (hk : k ≤ endIndex) (X : Bloc) (t : UnitTorus) :
    ∀ᵐ z ∂ν₀, (shapeMotion board hk X).perturb.raw t z -
      (shapeMotion board (hi.trans hk) X).perturb.raw t z =
      ∑ p ∈ board.batch hk i, (shapeMotion board hk X).perturb.term t p z := by
  let F := (shapeMotion board hk X).perturb
  let S := (board.pairs hk).active
  have he : (board.pairs (hi.trans hk)).active.image (extendLink hi) =
      S.filter (fun p => (p.1.1.1:ℕ) < i) := prefix_links hi
  filter_upwards [ae_all_iff.mpr (prolong_rate board hi hk X t)] with z hz
  have hu : (shapeMotion board (hi.trans hk) X).perturb.raw t z =
      ∑ p ∈ S.filter (fun p => (p.1.1.1:ℕ) < i), F.term t p z := by
    rw [← he,Finset.sum_image (extendLink_injective (N:=N) (A:=A) (θ:=τ) hi).injOn]
    exact Finset.sum_congr rfl fun p _ => hz p
  rw [hu,sub_eq_iff_eq_add']
  have hb := Finset.sum_filter_add_sum_filter_not S (fun p => (p.1.1.1:ℕ) < i)
    (fun p => F.term t p z)
  simp only [not_lt] at hb
  exact hb.symm


end Move
end ShapeGauges
end Critical.Shield.Method.Vary
end