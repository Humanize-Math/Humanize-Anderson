import PaperAlignment.ShapeAlarmFourthRows
import PaperAlignment.ShapeChordSensor
import PaperAlignment.ShapeChordFlat

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance instShapeAlarmFourthSensor : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000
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


open Tangent.Origin Tangent.Radii Gauge.Shot TwoLoop.Return.Difference
open TwoLoop.Return.Difference.Fourth (Estimate)

include hw in
theorem sensor_flat (τ : ℝ) (p : Fit N A τ) (hu : β ≤ 1/100000000)
    (U : ℕ → Bloc → (ℕ → Ω) → Op) (X : Bloc) (hX : X.1 = 0) :
    (shapeSensor hw p hu U).symbol 0 X =
      ((F.pinned r₀).scheduled p hu (Nat.zero_le _)).pairedSymbol hw.self_of_nhds hw
        (Tangent.Radii.radius N A τ 0) X := by
  simp only [shapeSensor,Nat.zero_min,paired_apply,Shot.pairedSymbol_apply]
  exact congrArg Fourth.even (flat_spectrum _ _ hw _ X hX)

theorem sensor_homogeneous (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (B J : ℝ)
    (hu : β ≤ 1/100000000) :
    ∀ᶠ N in atTop, ∀ {A τ : ℝ} {F : ShapeGauges W φ ψ m B A} {r₀ : Shape} {w : Input}
    (hw : ∀ᶠ u in 𝓝 w, (F.pinned r₀).Room u) (p : Fit N A τ)
    (U : ℕ → Bloc → (ℕ → Ω) → Op), w ∈ Plate β J A →
    let σ := Tangent.Radii.radius N A τ 0
    let j := F.grid.firstFace (Real.log σ)
    let h := hw.self_of_nhds
    let g := w.2.1.2.1
    let X := (shapeSensor hw p hu U).symbol 0
    h.Activation j (Real.exp (-β*A)) →
    ((F.pinned r₀).scheduled p hu (Nat.zero_le _)).Signal h σ (root N)
      (TwoLoop.Return.FinitePart.segment φ ψ r₀ r₀.property) →
    Estimate (X (0,1,0,0)) (σ^2 * root N^(-30:ℤ)) ∧
    Estimate (X (0,0,g,0)) (σ^2 * (1/50)) ∧
      ∀ u, Estimate (X (0,0,0,u)) (σ^2 * (root N^(-5:ℤ)*‖u‖)) := by
  filter_upwards [shape_fourth_rows W φ ψ m B J hu,
    Tangent.Origin.grows.eventually (eventually_ge_atTop (1:ℝ))] with N hf hN
  intro A τ F r₀ w hw p U hp σ j h g X ha hs
  obtain ⟨hl,hn,hk⟩ := hf r₀.property hw p hp ha hs
  have he (v : Bloc) (hv : v.1 = 0) : X v =
      ((F.pinned r₀).scheduled p hu (Nat.zero_le _)).pairedSymbol h hw σ v :=
    sensor_flat hw τ p hu U v hv
  refine ⟨?_,?_,?_⟩
  · rw [he _ rfl]; exact hl
  · rw [he _ rfl]; exact hn
  intro u
  rw [he _ rfl]
  exact (hk u).weaken (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (zpow_le_zpow_right₀ hN (by decide : (-20:ℤ) ≤ -5)) (norm_nonneg _)) (sq_nonneg _))

end ShapeGauges
end Critical.Shield.Method.Vary
end
