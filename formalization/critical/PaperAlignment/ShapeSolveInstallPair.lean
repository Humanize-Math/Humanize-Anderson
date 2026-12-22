import PaperAlignment.ShapeSolveInstalled

/-! The physical restart uses the input velocity at the upper and lower faces. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance solveInstallPairOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 75000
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

variable (f : Fit N A τ) (hu : β ≤ 1/100000000)
variable (U : ℕ → Bloc → (ℕ → Ω) → Op)
local notation "sensor₀" => shapeSensor hw f hu U
local notation "room₀" => hw.self_of_nhds


include hw in
def shapeCell (i : ℕ) : Contact (ℕ → Ω) β :=
  (room₀).contact ((F.pinned r₀).scheduled f hu (min_le_right i (endIndex))).bound
    ((F.pinned r₀).scheduled f hu (min_le_right i (endIndex))).arc

theorem shapeCell_reference (i : ℕ) :
    (shapeCell hw f hu i).a = Readout.reference (room₀).data := by
  unfold shapeCell Room.contact
  rfl

theorem shapeCell_scale {i : ℕ} (hi : i ≤ endIndex) :
    (shapeCell hw f hu i).S = (rad i)^2 := cell_scale hw f hu i hi

theorem shapeCell_sample (i : ℕ) (X : Bloc) (x : UnitTorus × UnitTorus) (z : ℕ → Ω) :
    (sensor₀).sample i X x z =
    Reading.report (shapeCell hw f hu i).positive
      (Shot.sandwich (shapeCell hw f hu i) z (directionAt (rad 0) w.2.1.2.1 X).2.1
        (shiftedMotion hw N τ U i X z)) x := rfl

def installed_pair (V : ℕ → Bloc → (ℕ → Ω) → Op) (hj : j < endIndex) (X : Bloc) :
    (sensor₀).Pair X j where
  β := β
  top := shapeCell hw f hu (j+1)
  low := shapeCell hw f hu j
  same := (shapeCell_reference hw f hu (j+1)).trans (shapeCell_reference hw f hu j).symm
  matrix := by rw [shapeCell_reference]; rfl
  upper := shapeCell_scale hw f hu (i:=j+1) hj
  lower := shapeCell_scale hw f hu hj.le
  tangent := (directionAt (rad 0) w.2.1.2.1 X).2.1
  insertion := shiftedMotion hw N τ U (j+1) X
  incoming := shiftedMotion hw N τ V j X
  sample := shapeCell_sample hw f hu U (j+1) X

end ShapeGauges
end Critical.Shield.Method.Vary
