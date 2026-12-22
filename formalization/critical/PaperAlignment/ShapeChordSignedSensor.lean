import PaperAlignment.ShapeChordSignedRoom
import PaperAlignment.ShapeChordSignedScalar
import PaperAlignment.ShapeChordSignedSymbol
import PaperAlignment.ShapeFourthInsert
import PaperAlignment.ShapeAlarmFourthFlat
import PaperAlignment.ShapeChordSensor

/-! Initial fourth differences for the nonhomogeneous column of the
actual sensor. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance chordSignedSensorOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 550000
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
open TwoLoop.Return.Difference.Fourth (Estimate)
theorem sensor_signed (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (B J : ℝ) (hu : β ≤ 1/100000000) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ N in atTop, ∀ {A τ : ℝ} {F : ShapeGauges W φ ψ m B A}
    {r₀ : Shape} {w : Input} (hw : ∀ᶠ u in 𝓝 w, (F.pinned r₀).Room u) (f : Fit N A τ)
    (U : ℕ → Bloc → (ℕ → Ω) → Op), w ∈ Plate β J A →
    let σ := Tangent.Radii.radius N A τ 0
    let j := F.grid.firstFace (Real.log σ)
    let h := hw.self_of_nhds
    let g := w.2.1.2.1
    let X := (shapeSensor hw f hu U).symbol 0
    h.Activation j (Real.exp (-β*A)) → (ν₀).real (h.safe j)ᶜ ≤ Real.exp (-A) →
    Estimate (X (1,0,0,0)) (σ^2*(g^2*(D/root N^2))) := by
  obtain ⟨C,R,_,_,hr⟩ := Shot.shape_flight_ready W φ ψ m B J hu
  obtain ⟨D,hD,hd⟩ := physical_signed_fourth (W:=W) φ ψ β J
  refine ⟨D+245760,by positivity,?_⟩
  filter_upwards [hd,hr,Shot.shape_flat_all W m B J hu,Shot.chord_zone W m B hu,
    initial_signals W φ ψ m B J hu,grows.eventually (eventually_ge_atTop (1:ℝ))]
    with N he h₀ hf hz h₁ hx
  intro A τ F r₀ w hw f U hp σ j h g X ha hE
  let r := (F.pinned r₀).scheduled f hu (Nat.zero_le _)
  have hc : h.data.g = g := (values h.pos w.2.1 h.inside).2.1
  have hg : 0 < g := h.data.g_positive.trans_eq hc
  have hs : 0 < σ := f.pos (Nat.zero_le _)
  obtain ⟨hψ,hφ,_⟩ := h₁ h f hp ha hE
  obtain ⟨h₂,-⟩ := h₀ r₀.property h f hp ha
  have h₃ := signed_inserted_fourth h₂ (hf h f hp) (hz h f ha)
  have h₄ := signed_residual_fourth r h hψ hφ h₃
  have h₅ := signed_symbol r h hw h₄ (he h f hu hp)
  rw [hc] at h₅
  change Estimate (paired ((F.pinned r₀).scheduled f hu
    (min_le_right 0 (Tangent.Radii.count N A τ))) h hw σ (1,0,0,0)) _
  simp only [min_eq_left (Nat.zero_le _)]
  exact h₅.weaken (signed_fourth_scale hx hs (inverse_strength hp f hg))
end ShapeGauges
end Critical.Shield.Method.Vary
end