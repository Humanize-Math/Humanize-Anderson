import PaperAlignment.ShapeChordSymbol
import PaperAlignment.ShapeChordCoupling
import PaperAlignment.ShapeSolveSensor
import Critical.PivotSchedule

/-! Scheduling: the measurement, Fourier symbol and third cumulant
use the same contact at each radius. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance chordSensorOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 180000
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

open Tangent
open Gauge.Shot (sandwich)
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

open TwoLoop.Return.Difference Tangent.Radii
variable {τ : ℝ} (f : Fit N A τ) (hu : β ≤ 1/100000000)
local notation "endIndex" => Tangent.Radii.count N A τ
local notation "rad" => Tangent.Radii.radius N A τ
local notation "stage" => (F.pinned r₀)


include f hu hw in
theorem cell_scale (i : ℕ) (hi : i ≤ endIndex) :
    ((hw.self_of_nhds).contact ((F.pinned r₀).scheduled f hu (min_le_right i (endIndex))).bound ((F.pinned r₀).scheduled f hu (min_le_right i (endIndex))).arc).S = (rad i)^2 := by
  change Real.exp (-(-Real.log (rad (min i (endIndex)))))^2 = _
  rw [min_eq_left hi,neg_neg,Real.exp_log (f.pos hi)]

include f hw in
theorem cell_small (i : ℕ) (hi : i ≤ endIndex) : (rad i)^2 ≤ 1 := by
  have ha := mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hi)) f.width.le
  have hr := (f.brackets hi).2
  have hx : rad i ≤ 1 := hr.trans (Real.exp_le_one_iff.mpr (by
    unfold Tangent.Radii.phase
    linarith only [ha,(stage).pos]))
  exact pow_le_one₀ (f.pos hi).le hx

def shapeTable (i : ℕ) := channels ((F.pinned r₀).scheduled f hu (min_le_right i (endIndex))) (hw.self_of_nhds) (rad 0)

def shiftedMotion (N' τ' : ℝ) (U : ℕ → Bloc → (ℕ → Ω) → Op) (i : ℕ) (X : Bloc) (z : ℕ → Ω) :=
  let v := directionAt (Tangent.Radii.radius N' A τ' 0) w.2.1.2.1 X
  (hw.self_of_nhds).velocity v z ((hw.self_of_nhds).shapeJet φ ψ v X.1 z)
    (F.grid.firstFace (Real.log (Tangent.Radii.radius N' A τ' (min i (Tangent.Radii.count N' A τ'))))) + U i X z

def shapeSensor (U : ℕ → Bloc → (ℕ → Ω) → Op) : Match.ShapeSolve.Sensor (ν₀) N A τ where
  fit := f
  symbol i := paired ((F.pinned r₀).scheduled f hu (min_le_right i (endIndex))) (hw.self_of_nhds) hw (rad 0)
  G := (hw.self_of_nhds).data.G
  cube := (hw.self_of_nhds).cube
  short := cell_small hw f
  expected i := expected ((F.pinned r₀).scheduled f hu (min_le_right i (endIndex))) (hw.self_of_nhds) (rad 0)
  release i hi X := by
    have hh := paired_released ((F.pinned r₀).scheduled f hu (min_le_right i (endIndex))) (hw.self_of_nhds) hw (rad 0) X
    rw [cell_scale hw f hu i hi] at hh
    exact hh
  slots i := (shapeTable hw f hu i).channels
  noise i := varianceRow ((F.pinned r₀).scheduled f hu (min_le_right i (endIndex))) (hw.self_of_nhds) hw (rad 0)
  variance i X := (marginal_variance ((F.pinned r₀).scheduled f hu (min_le_right i (endIndex))) (hw.self_of_nhds) hw (rad 0) X).symm
  law i := (ν₀).restrict ((hw.self_of_nhds).safe (F.grid.firstFace (Real.log (rad (min i (endIndex))))))
  le _ := Measure.restrict_le_self
  sample i X t z := Reading.report ((hw.self_of_nhds).contact ((F.pinned r₀).scheduled f hu (min_le_right i (endIndex))).bound ((F.pinned r₀).scheduled f hu (min_le_right i (endIndex))).arc).positive
    (sandwich ((hw.self_of_nhds).contact ((F.pinned r₀).scheduled f hu (min_le_right i (endIndex))).bound ((F.pinned r₀).scheduled f hu (min_le_right i (endIndex))).arc) z (directionAt (rad 0) w.2.1.2.1 X).2.1 (shiftedMotion hw N τ U i X z)) t

end ShapeGauges
end Critical.Shield.Method.Vary
end