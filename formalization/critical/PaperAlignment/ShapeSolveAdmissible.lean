import PaperAlignment.ShapeSolveReport
import PaperAlignment.ShapeSolveComponents

/-! All three components of a restart have finite moment on the upper event. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance solveAdmissibleOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 490000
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
open scoped ENNReal
local notation "restart₀" => installed_pair board.room board.fit board.small
  (upperValue board) (oldValue board)

theorem shifted_motion_mem {i k : ℕ} (hi : i ≤ endIndex) (hk : k ≤ endIndex) (X : Bloc)
    {U : ℕ → Bloc → (ℕ → Ω) → Op} (hU : U i X = fedValue board hk X (indices i)) :
    MemLp (shiftedMotion board.room N τ U i X) 128 ((d₀).law i) := by
  let p := (stage).scheduled board.fit board.small (min_le_right i (endIndex))
  have hv := finite_velocity (stageRoom) board.room (arcDirectionAt (rad 0) w.2.1.2.1 X)
    X.1 rfl p.bound (by decide : (128:ℕ) ≠ 0)
  rw [show ((128:ℕ):ℝ≥0∞) = 128 by norm_num] at hv
  have hh := responseValue_mem board hk X (motionRows board X k) p.bound
  have he : indices i = indices (min i (endIndex)) := congrArg (indices) (min_eq_left hi).symm
  have ht : MemLp (U i X) 128 ((d₀).law i) := by
    rw [hU]
    unfold fedValue
    rw [he]
    exact hh
  exact hv.add ht

theorem same_motion_mem (hj : j < endIndex) (hr : Regime C N τ) (X : Bloc) :
    MemLp ((restart₀ hj X).fromBelow) 128 ((d₀).law (j+1)) := by
  let p := (stage).scheduled board.fit board.small (min_le_right (j+1) (endIndex))
  have hh := (stage).potential_meas (indices (min (j+1) (endIndex))) w
  rw [funext ((stageRoom).potential _)] at hh
  let c := (stageRoom).contact p.bound p.arc
  have hU := (shifted_motion_mem board hj.le hj X (oldValue_eq board hj X)).mono_measure
    (physical_law_le board hj hr)
  letI : IsFiniteMeasure ((d₀).law (j+1)) :=
    isFiniteMeasure_of_le _ ((d₀).le (j+1))
  exact Shot.sandwich_mem c hh (fun z => (stageRoom).bounded p.bound (restore W z)) hU
    (directionAt (rad 0) w.2.1.2.1 X).2.1

theorem physical_admissible (hj : j < endIndex) (hr : Regime C N τ) (X : Bloc) :
    (restart₀ hj X).Admissible := by
  letI : IsFiniteMeasure ((d₀).law (j+1)) :=
    isFiniteMeasure_of_le _ ((d₀).le (j+1))
  exact (restart₀ hj X).admissible hj (physical_old_mem board hj hr X)
    (same_motion_mem board hj hr X)
    (physicalRow_mem board hj hj X (upperValue_eq board hj X))

end ShapeGauges
end Critical.Shield.Method.Vary
end
