import PaperAlignment.ShapeChordPolyJoin
import PaperAlignment.ShapeChordFirstEntry
import PaperAlignment.ShapeReadNoise
import PaperAlignment.ShapeBubbleOrigin

/-! Initial mass, covariance and kinetic bounds for the actual
mollifier direction, uniformly over the entire chord. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance chordPolyActualOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 610000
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


theorem segment_entry (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (hprof : m.Profiles)
    (B J : ℝ) (hu : β ≤ 1/100000000) :
    ∀ᶠ K in atTop, ∀ᶠ N in atTop, ∀ {A τ : ℝ} {F : ShapeGauges W φ ψ m B A}
    {r₀ : Shape} {w : Input} (hw : ∀ᶠ u in 𝓝 w, (F.pinned r₀).Room u) (f : Fit N A τ)
    (U : ℕ → Bloc → (ℕ → Ω) → Op), w ∈ Plate β J A → w.2.1.2.1^2 * N ≤ 64 →
    let σ := Tangent.Radii.radius N A τ 0
    let j := F.grid.firstFace (Real.log σ)
    let h := hw.self_of_nhds
    let g := w.2.1.2.1
    let T := (shapeSensor hw f hu U).rows
    h.Activation j (Real.exp (-β*A)) → (ν₀).real (h.safe j)ᶜ ≤ Real.exp (-100*A) →
    Match.ShapeSolve.Entry T (Real.exp A) (K*(g^2)^2) (K/200*g^2) := by
  obtain ⟨D,hD,hr⟩ := start_rates W φ ψ β J
  obtain ⟨k,hk,hf⟩ := Mixing.finite_origin_size φ ψ
  filter_upwards [first_entry W φ ψ m B J hu,
    eventually_ge_atTop (4*(1+D+4+k))] with K h₀ hK
  filter_upwards [h₀,hr,segment_first_noise W φ ψ m hprof B J hu,
    start_compare W φ ψ m hprof B J hu] with N he h₁ h₂ h₃
  intro A τ F r₀ w hw f U hp hq σ j h g T ha hE
  have hn := zero_lt_one.trans f.positive
  have hA := hn.trans_le f.low
  have hE' : (ν₀).real (h.safe j)ᶜ ≤ Real.exp (-A) :=
    hE.trans (Real.exp_le_exp.mpr (by linarith only [hA]))
  refine he hw f U hp hq ha hE' (h₂ hw f U hp hq ha hE) ?_
  intro a ha' hm
  obtain ⟨hl,hm',hv⟩ := h₃ hw f U hp hq ha hE a ha' hm
  obtain ⟨-, -,hd⟩ := h₁ h h.cube f hp hq a ha'
  have ht : 0 < σ^2 := pow_pos (f.pos (Nat.zero_le _)) _
  exact Six.paid_mix hD.le hk.le hK hl (zero_bound ht) (hf r₀.val r₀.property) hm' hd hv
end ShapeGauges
end Critical.Shield.Method.Vary
end