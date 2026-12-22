import PaperAlignment.ShapeSolveReport
import PaperAlignment.ShapeSolveCompress
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance shapeMovedDepthOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



open scoped ENNReal
local notation "site" => shapeCell board.room board.fit board.small

theorem old_depth (hj : j ≤ endIndex) (X : Bloc) : (d₀).depth j X ≠ ⊤ := by
  obtain ⟨K,hK,hk⟩ := Reading.report_bound
  let a := site j
  have ha : a.S ≤ 1 :=
    (shapeCell_scale board.room board.fit board.small hj).le.trans ((d₀).short j hj)
  let Y := physicalRow board (upperValue board) j X
  have hY : MemLp Y 128 ((d₀).law j) :=
    physicalRow_mem board hj hj X (upperValue_eq board hj X)
  let V := fun z => K*a.S*‖Y z‖
  have hV : MemLp V 128 ((d₀).law j) := hY.norm.const_mul (K*a.S)
  apply ne_top_of_le_ne_top hV.2.ne
  apply iSup_le
  intro t
  refine eLpNorm_mono_ae ?_
  exact .of_forall fun z => (hk a.positive ha (Y z) t).trans (Real.le_norm_self _)

theorem old_price (hj : j ≤ endIndex) (X : Bloc) (p : Tangent.Budget) (x : Bloc)
    {Z : ℝ} (hz : 0 ≤ Z) (hj' : j ≤ p.J) :
    (d₀).rows.D j X ≤ p.W j*(Readings.size Z x + peak p ((d₀).rows.series X)) := by
  have hh := Blocks.le_peak (p:=p) (s:=(d₀).rows.series X) j hj'
  have he := mul_nonneg (p.weight j hj').le (Sensor.size_nn x hz)
  rw [mul_add,mul_comm (p.W j) (peak _ _)]
  exact hh.trans (le_add_of_nonneg_left he)

theorem old_sample (hj : j ≤ endIndex) (X : Bloc) (p : Tangent.Budget) (x : Bloc)
    {Z : ℝ} (hz : 0 ≤ Z) (hj' : j ≤ p.J) (y : UnitTorus × UnitTorus) :
    eLpNorm ((d₀).sample j X y) 128 ((d₀).law j) ≤ ENNReal.ofReal
      (p.W j*(Readings.size Z x + peak p ((d₀).rows.series X))) := by
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (old_price board hj X p x hz hj'))
  change _ ≤ ENNReal.ofReal ((d₀).depth j X).toReal
  rw [ENNReal.ofReal_toReal (old_depth board hj X)]
  exact le_iSup (fun t => eLpNorm ((d₀).sample j X t) 128 ((d₀).law j)) y
end ShapeGauges
end Critical.Shield.Method.Vary
end