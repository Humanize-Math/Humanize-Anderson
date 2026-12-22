import PaperAlignment.ShapeAlarmFourthSensor
import PaperAlignment.ShapeFourthSignal
import PaperAlignment.ShapeChordSensor
import PaperAlignment.ShapeChordFlat

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance instShapeAlarmFourthFinal : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem first_fourth (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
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
    (ν₀).real (h.safe j)ᶜ ≤ Real.exp (-A) →
    Estimate (X (0,1,0,0)) (σ^2 * root N^(-30:ℤ)) ∧
    Estimate (X (0,0,g,0)) (σ^2 * (1/50)) ∧
      ∀ u, Estimate (X (0,0,0,u)) (σ^2 * (root N^(-5:ℤ)*‖u‖)) := by
  filter_upwards [sensor_homogeneous W φ ψ m B J hu,
    Room.segment_fourth_signal W φ ψ m B J q.beta] with N hf hs
  intro A τ F r₀ w hw p U hp σ j h g X ha hE
  apply hf hw p U hp ha
  let s := F.pinned r₀
  let r := s.scheduled p hu (Nat.zero_le _)
  let a := h.contact r.bound r.arc
  have hj : j < s.grid.k := Shot.initial_index p hu s
  have hσ : 0 < σ := p.pos (Nat.zero_le _)
  have hv : a.S = σ^2 := by
    change Real.exp (-(-Real.log σ))^2 = _
    rw [neg_neg,Real.exp_log hσ]
  have hy : Real.sqrt a.S = σ := by rw [hv,Real.sqrt_sq hσ.le]
  have h' := hs r₀.property (.inr (.inr rfl)) h hp p hj r.arc ha hE hv
  rw [hy,hv] at h'
  exact h'

end ShapeGauges
end Critical.Shield.Method.Vary
end
