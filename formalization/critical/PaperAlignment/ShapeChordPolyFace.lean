import PaperAlignment.ShapeChordPolyRead
import PaperAlignment.ShapeChordSensor
import PaperAlignment.ShapeChordMeanBound

/-! Initial mass centering and the physical covariance row at the
actual first radius. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance chordPolyFaceOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 400000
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
open Gauge.Shot (allowance)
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


open Tangent.Origin


theorem start_moments (U : ℕ → Bloc → (ℕ → Ω) → Op) (a : ℝ)
    (hm : (shapeSensor hw f hu U).rows.m 0 (1,a,0,0) = 0) :
    let r := (F.pinned r₀).scheduled f hu (Nat.zero_le _)
    let σ := Tangent.Radii.radius N A τ 0
    let h := hw.self_of_nhds
    let D := maskedDirection r h σ a
    let X := r.centeredMode h
    Integrable D ν₀ ∧ Integrable (fun z => X z * D z) ν₀ ∧
    (∫ z, D z ∂ν₀) = 0 ∧
    (shapeSensor hw f hu U).rows.b 0 (1,a,0,0) = 2 * ∫ z, X z * D z ∂ν₀ := by
  intro r σ h D X
  have ht := kinetic_start h r (f.pos (Nat.zero_le _))
  change σ^2*paired ((F.pinned r₀).scheduled f hu (min_le_right 0 (Tangent.Radii.count N A τ)))
    h hw σ (1,a,0,0) 0 = 0 at hm
  simp only [min_eq_left (Nat.zero_le _)] at hm
  rw [←ht,paired_zero] at hm
  change _ ∧ _ ∧ _ ∧ varianceRow ((F.pinned r₀).scheduled f hu
    (min_le_right 0 (Tangent.Radii.count N A τ))) h hw σ (1,a,0,0) = _
  simp only [min_eq_left (Nat.zero_le _)]
  exact read_moments r h hw σ a hm
end ShapeGauges
end Critical.Shield.Method.Vary
end