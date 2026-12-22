import PaperAlignment.ShapeSolvePhysical
import Critical.AnnulusPointMeas

/-! The two sections in a restart are measured at different levels. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance solveReportsOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local notation "PT" => UnitTorus × UnitTorus
local notation "site" => shapeCell board.room board.fit board.small

def physicalRow (U : ℕ → Bloc → (ℕ → Ω) → Op) (i : ℕ) (X : Bloc) :=
  fedRow ((stage).scheduled board.fit board.small (min_le_right i (endIndex))) (stageRoom)
    (U i X) (rad 0) X

theorem physicalRow_mem {i k : ℕ} (hi : i ≤ endIndex) (hk : k ≤ endIndex) (X : Bloc)
    {U : ℕ → Bloc → (ℕ → Ω) → Op} (hU : U i X = fedValue board hk X (indices i)) :
    MemLp (physicalRow board U i X) 128 ((d₀).law i) := by
  let p := (stage).scheduled board.fit board.small (min_le_right i (endIndex))
  refine fedRow_mem p (stageRoom) board.room (U i X) ?_ (rad 0) X
  have hh := responseValue_mem board hk X (motionRows board X k) p.bound
  rw [hU]
  have he : indices i = indices (min i (endIndex)) := congrArg (indices) (min_eq_left hi).symm
  unfold fedValue
  rw [he]
  exact hh

theorem physical_sample_meas {i : ℕ} (hi : i ≤ endIndex) (X : Bloc) (x : PT) :
    AEStronglyMeasurable ((d₀).sample i X x) ((d₀).law i) := by
  let c := site i
  let f (T : UnitTorusOperator) := Reading.report c.positive T x
  have hf : Continuous f := by
    unfold f Reading.report physicalHeatSmoothedKernel
    fun_prop
  have hh := physicalRow_mem board hi hi X (upperValue_eq board hi X)
  exact hf.comp_aestronglyMeasurable hh.1

theorem physical_law_le (hj : j < endIndex) (hr : Regime C N τ) :
    (d₀).law (j+1) ≤ (d₀).law j := by
  change (ν₀).restrict ((stageRoom).safe (indices (min (j+1) (endIndex)))) ≤
    (ν₀).restrict ((stageRoom).safe (indices (min j (endIndex))))
  rw [min_eq_left (show j+1 ≤ endIndex from hj),min_eq_left hj.le]
  exact Measure.restrict_mono (Shot.later_safe (stageRoom)
    (board.level_le hj (Nat.le_succ j) hr)) le_rfl

local notation "restart₀" => installed_pair board.room board.fit board.small
  (upperValue board) (oldValue board)

theorem physical_old_mem (hj : j < endIndex) (hr : Regime C N τ) (X : Bloc) :
    MemLp ((restart₀ hj X).past) 128 ((d₀).law (j+1)) :=
  (physicalRow_mem board hj.le hj X (oldValue_eq board hj X)).mono_measure
    (physical_law_le board hj hr)

end ShapeGauges
end Critical.Shield.Method.Vary
end
