import PaperAlignment.ShapeChordFlat
import PaperAlignment.ShapeChordSensor
import Critical.PivotMeasured

/-! The new rows restrict exactly to the old rows on the subspace
with no shape or cutoff motion. Thus the original mass and kinetic
estimates for the homogeneous directions apply without loss. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance chordSamenessOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable (U : ℕ → Bloc → (ℕ → Ω) → Op) (b : Gauge.Bounds) (i : ℕ) (hi : i ≤ Tangent.Radii.count N A τ)
  (X : Bloc) (hX : X.1 = 0)

include hi hX in
theorem same_mass : ((shapeSensor hw f hu U).rows).m i X = ((F.pinned r₀).measurements f hu hw b).m i X := by
  change (rad i)^2 * paired ((F.pinned r₀).scheduled f hu (min_le_right i (endIndex))) hw.self_of_nhds hw (rad 0) X 0 = _
  let r := (stage).scheduled f hu (min_le_right i (endIndex))
  have hs := cell_scale hw f hu i hi
  change _ = r.massRow hw.self_of_nhds hw (rad 0) X
  rw [r.massRow_eq hw.self_of_nhds hw (rad 0) X,hs]
  exact congrArg ((rad i)^2 * ·) ((Fourth.even_zero _).trans
    (congrFun (flat_spectrum r hw.self_of_nhds hw (rad 0) X hX) 0))

include hX in
theorem same_matrix : ((shapeSensor hw f hu U).rows).z i X = ((F.pinned r₀).measurements f hu hw b).z i X := by
  change Match.project (paired ((F.pinned r₀).scheduled f hu (min_le_right i (endIndex))) hw.self_of_nhds hw (rad 0) X) =
    Match.project (((F.pinned r₀).scheduled f hu (min_le_right i (endIndex))).spectrum hw.self_of_nhds hw (rad 0) X)
  rw [paired_apply,Fourth.even_project,flat_spectrum _ _ hw _ X hX]

include hX in
theorem same_variance : ((shapeSensor hw f hu U).rows).b i X = ((F.pinned r₀).measurements f hu hw b).b i X :=
  flat_variance ((F.pinned r₀).scheduled f hu (min_le_right i (endIndex))) hw.self_of_nhds hw (rad 0) X hX

end ShapeGauges
end Critical.Shield.Method.Vary
end