import PaperAlignment.ShapeSolveLink
import PaperAlignment.ShapeSolveMesh
import PaperAlignment.ShapeChordSensor

/-! Installation of the same shaped operators in the signed readings and in the point restart. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance solveInstalledOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 124000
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
private theorem face_paired (σ : ℝ) (X : Bloc) :
    Cubic.paired ν₀ (shapeRecords h σ X (k₀) y) = paired p h hw σ X := by
  rw [shape_records_eq p,Cubic.paired,paired_apply]
  exact congrArg TwoLoop.Return.Difference.Fourth.even
    (funext (marginal_spectrum p h hw σ X))

theorem installed_faces : Faces (room₀) (sensor₀) := by
  refine ⟨hu,?_,?_⟩
  · intro i hi X
    change Cubic.paired ν₀ (shapeRecords (room₀) (rad 0) X (indices i) (rtime i)) =
      paired ((F.pinned r₀).scheduled f hu (min_le_right i (endIndex))) (room₀) hw (rad 0) X
    have hr := face_paired ((F.pinned r₀).scheduled f hu (min_le_right i (endIndex))) (room₀) hw (rad 0) X
    exact (congrArg (fun k => Cubic.paired ν₀ (shapeRecords (room₀) (rad 0) X (indices k) (rtime k)))
      (min_eq_left hi).symm).trans hr
  intro i hi X
  change _ = (channels ((F.pinned r₀).scheduled f hu (min_le_right i (endIndex))) (room₀) (rad 0)).channels X
  exact (congrArg (fun k => shapeRecords (room₀) (rad 0) X (indices k) (rtime k)) (min_eq_left hi).symm).trans
    (shape_records_eq ((F.pinned r₀).scheduled f hu (min_le_right i (endIndex))) (room₀) _ _)


end ShapeGauges
end Critical.Shield.Method.Vary
