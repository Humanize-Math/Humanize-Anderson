import PaperAlignment.ShapeSolveFollow

/-! The two readings use the same feedback history between scales. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance solvePathOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local notation "restart₀" => installed_pair board.room board.fit board.small
  (upperValue board) (oldValue board)
local notation "scanScale" => normalization A (rad 0) (Prod.fst (Prod.snd (Prod.fst (Prod.snd w))))

def integratedPath (hj : j < endIndex) (X : Bloc) (z : ℕ → Ω) (l : ℕ) :=
  inputJet (stageRoom) (rad 0) X l z + fedValue board hj X l z

local notation "v₀" => arcDirectionAt (rad 0) (Prod.fst (Prod.snd (Prod.fst (Prod.snd w))))

theorem physical_path (hj : j < endIndex) (hr : Regime C N τ) (X : Bloc) :
    ∀ᵐ z ∂((d₀).law (j+1)),
      (stageRoom).Follows z (v₀ X) (integratedPath board hj X z)
        (indices j) (indices (j+1)) := by
  let d := shapeMotion board hj X
  have ha : 1 ≤ A := board.fit.positive.le.trans board.fit.low
  have hk : indices (j+1) ≤ F.grid.k := ((stage).scheduled board.fit board.small hj).bound
  have hu : Shot.Propagates (stageRoom) 0 d.response (indices j) (indices (j+1)) := by
    refine (stageRoom).propagates _ _ _ _ board.room hk ?_
    intro l hl
    apply d.silent ha
    intro i _
    exact Nat.lt_succ.mpr ((board.level_le hj.le (Nat.le_of_lt_succ i.1.1.1.isLt) hr).trans
      (Finset.mem_Ico.mp hl).1)
  have he : (d₀).law (j+1) = (ν₀).restrict ((stageRoom).safe (indices (j+1))) := by
    change (ν₀).restrict ((stageRoom).safe (indices (min (j+1) (endIndex)))) = _
    rw [min_eq_left (show j+1 ≤ endIndex from hj)]
  rw [he]
  exact (stageRoom).shape_follows hk hu (v₀ X)
    ((stageRoom).shapeJet φ ψ (v₀ X) X.1) (scanScale X)

theorem physical_endpoints (hj : j < endIndex) (X : Bloc) (z : ℕ → Ω) :
    (restart₀ hj X).insertion z = integratedPath board hj X z (indices (j+1)) ∧
    (restart₀ hj X).incoming z = integratedPath board hj X z (indices j) := by
  unfold installed_pair
  dsimp only [shiftedMotion,integratedPath]
  rw [upperValue_eq board (show j+1 ≤ endIndex from hj),oldValue_eq board hj,
    min_eq_left (show j+1 ≤ endIndex from hj),min_eq_left hj.le]
  exact ⟨rfl,rfl⟩

theorem physical_jump_sum (hj : j < endIndex) (hr : Regime C N τ) (X : Bloc) :
    ∀ᵐ z ∂((d₀).law (j+1)), (restart₀ hj X).insertion z - (restart₀ hj X).incoming z =
      ∑ l ∈ Finset.Ico (indices j) (indices (j+1)),
        (stage).update l ((stageRoom).maskRate l z (v₀ X) (integratedPath board hj X z l)) := by
  filter_upwards [physical_path board hj hr X] with z hz
  obtain ⟨hu,hl⟩ := physical_endpoints board hj X z
  rw [hu,hl]
  exact (stageRoom).charges z (v₀ X) (integratedPath board hj X z) hz
    (board.level_le hj (Nat.le_succ j) hr) le_rfl

end ShapeGauges
end Critical.Shield.Method.Vary
end
