import PaperAlignment.ShapeChordUnitEntry
import PaperAlignment.ShapeChordUniformFirst

/-! Initial mass pivot for each actual fixed shape and the whole
box of trial noise and matrix corrections. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance chordFirstScalarOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


theorem first_scalar (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (B J : ℝ) (hu : β ≤ 1/100000000) :
    ∀ᶠ N in atTop, ∀ {A τ : ℝ} {F : ShapeGauges W φ ψ m B A} {r₀ : Shape} {w : Input}
    (hw : ∀ᶠ u in 𝓝 w, (F.pinned r₀).Room u) (f : Fit N A τ) (U : ℕ → Bloc → (ℕ → Ω) → Op),
    w ∈ Plate β J A → w.2.1.2.1^2 * N ≤ 64 →
    let j := F.grid.firstFace (Real.log (Tangent.Radii.radius N A τ 0))
    let h := hw.self_of_nhds
    let T := (shapeSensor hw f hu U).rows
    h.Activation j (Real.exp (-β*A)) → (ν₀).real (h.safe j)ᶜ ≤ 1/100 →
    ∀ b H, |b| ≤ w.2.1.2.1 → ‖H‖ ≤ 1 →
      T.m 0 (0,1,0,0) ≠ 0 ∧ |T.m 0 (1,0,b,H)| ≤ Real.exp A*|T.m 0 (0,1,0,0)| := by
  obtain ⟨C,R,_,_,hF⟩ := Shot.shape_flight_ready W φ ψ m B J hu
  obtain ⟨L,hL⟩ := eventually_atTop.1 (scalar_allowance q.beta (by linarith only [hu]))
  filter_upwards [segment_first_mass W φ ψ m B J hu,hF,
      Shot.chord_zone W m B hu,eventually_ge_atTop L] with N h₁ hf hd hl
  intro A τ F r₀ w hw f U hp hs j h T ha hv b H hb hH
  have h₀ := (hf r₀.property h f hp ha).1
  exact first_estimate hw f hu U hp hs ha hv (h₁ r₀) h₀
    (hd h f ha) (hL A (hl.trans f.low)) b H hb hH

end ShapeGauges
end Critical.Shield.Method.Vary
end