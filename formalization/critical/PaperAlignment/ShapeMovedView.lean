import PaperAlignment.ShapeMovedRoot
import Critical.AnnulusFreeJointField
import Critical.AnnulusFreeView

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance shapeMovedViewOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance movedViewSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance movedViewBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical


local instance shapeMoveJointVolume :
    IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩

theorem law_next (hj : j < endIndex) :
    (d₀).law (j+1) = board.pointLaw (j+1) := by
  change (ν₀).restrict ((stageRoom).safe (indices (min (j+1) (endIndex)))) = _
  rw [min_eq_left (show j+1 ≤ endIndex from hj)]
  rfl
theorem direction_meas (hj : j < endIndex) (X : Bloc) :
    StronglyMeasurable (fun u : UnitTorus × (ℕ → Ω) => stepDirection board hj X u.2 u.1) := by
  let v := shapeMotion board (k:=j+1) hj X
  let S := (board.pairs (k:=j+1) hj).stencil (endLevel)
  let Y := v.measures.realize W S
  exact (FreeSum.whirl_measured (board.slice_order hj) (board.rowDen hj)
    (rowValue board hj X) (board.rowNoise hj) (board.rowBasis hj) (rowGradient board hj X)
    (fun i => Y.tested (board.rowTag hj i))
    (fun i => scalarSample_measurable W (S.measured (board.rowTag hj i)))
    (fun i => (S.measured (board.rowTag hj i)).comp_measurable measurable_fst)
    (fun i => Y.moved (board.rowTag hj i))).const_smul (-normalization A (rₓ) w.2.1.2.1 X)

def rowSample (hj : j < endIndex) (X : Bloc) (t : UnitTorus) (z : ℕ → Ω) :=
  readRoot board hj.le X z + board.rowTest hj.le z (stepDirection board hj X z t)

theorem rowSample_meas (hj : j < endIndex) (hr : Regime C N τ) (X : Bloc) :
    AEStronglyMeasurable (Function.uncurry (rowSample board hj X))
      ((volume : Measure UnitTorus).prod (board.pointLaw (j+1))) := by
  letI : IsFiniteMeasure (board.pointLaw (j+1)) := by unfold Board.pointLaw; infer_instance
  exact ((readRoot_strong board hj.le X).aestronglyMeasurable.comp_quasiMeasurePreserving
    (f:=@Prod.snd UnitTorus (ℕ → Ω)) Measure.quasiMeasurePreserving_snd).add
      (FreeSum.random_rate_prod (T:=board.rowTest hj.le) (board.rowTest_meas hj hr)
        (direction_meas board hj X))


theorem moved_integral (hj : j < endIndex) (hp : GreenSum.Room N τ (GreenSum.roomCost β))
    (X : Bloc) (x : PT) :
    (restart₀ hj X).moved x = (board.exactView hj hp).paired x (remainingKernel board j X) := by
  funext z
  change Reading.report ((site (j+1)).positive)
    (Reading.carry (site (j+1)) (site j) (remainingKernel board j X z)) x = _
  rw [moved_site board (show j+1 ≤ endIndex from hj),moved_site board hj.le]
  let v := board.exactView hj hp
  let a := board.site (j:=j+1) hj
  let b := board.site (j:=j) hj.le
  have h : 2*b.S ≤ v.w^2 := v.spans
  exact (Reading.carry_test a b h v.small (board.site_time hj)
    (board.site_pair hj) v.positive (remainingKernel board j X z) x).trans (by
      change ((a.S:ℂ)⁻¹ * _) = ((v.w^2:ℝ):ℂ)⁻¹ * _
      exact congrArg (fun q : ℝ => (q:ℂ)⁻¹ * FreeSum.Weight.test v.positive
        v.active v.spans v.small v.a (remainingKernel board j X z) x)
        (show a.S = v.w^2 from board.site_time (j:=j+1) hj))


end Move
end ShapeGauges
end Critical.Shield.Method.Vary
end