import PaperAlignment.ShapeChordSignedSignal
import PaperAlignment.ShapeFourthSignal

/-! Initial fourth differences for both endpoint tests and the current
mollifier, all evaluated on the same recorded trajectory. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance chordSignedRoomOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Outer
theorem initial_signals (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (B J : ℝ) (hu : β ≤ 1/100000000) :
    ∀ᶠ N in atTop, ∀ {A τ : ℝ} {F : ShapeGauges W φ ψ m B A} {r₀ : Shape} {w : Input}
    (h : (F.pinned r₀).Room w) (f : Fit N A τ), w ∈ Plate β J A →
    let r := (F.pinned r₀).scheduled f hu (Nat.zero_le _)
    let σ := Tangent.Radii.radius N A τ 0
    let j := F.grid.firstFace (Real.log σ)
    h.Activation j (Real.exp (-β*A)) → (ν₀).real (h.safe j)ᶜ ≤ Real.exp (-A) →
    r.Signal h σ (root N) ψ ∧ r.Signal h σ (root N) φ ∧
      r.Signal h σ (root N) (segment φ ψ r₀.val r₀.property) := by
  filter_upwards [Room.segment_fourth_signal W φ ψ m B J q.beta] with N he
  intro A τ F r₀ w h f hp r σ j ha hE
  have hs : 0 < σ := f.pos (Nat.zero_le _)
  have hj : j < (F.pinned r₀).grid.k := Shot.initial_index f hu (F.pinned r₀)
  let v := h.contact hj.le r.arc
  have ht : v.S = σ^2 := by
    change Real.exp (-(-Real.log σ))^2 = _
    rw [neg_neg,Real.exp_log hs]
  have h₀ (χ : UnitTorusMollifier) (hχ : χ = φ ∨ χ = ψ ∨ χ = segment φ ψ r₀.val r₀.property) :
      r.Signal h σ (root N) χ := by
    have hu' := he r₀.property hχ h hp f hj r.arc ha hE ht
    have h₁ : (h.contact hj.le r.arc).S = σ^2 := ht
    rw [h₁,Real.sqrt_sq hs.le] at hu'
    exact hu'
  exact ⟨h₀ ψ (.inr (.inl rfl)),h₀ φ (.inl rfl),h₀ _ (.inr (.inr rfl))⟩
end ShapeGauges
end Critical.Shield.Method.Vary
end