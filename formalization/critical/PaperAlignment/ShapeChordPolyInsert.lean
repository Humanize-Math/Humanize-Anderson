import PaperAlignment.ShapeChordPolyRaw
import PaperAlignment.ShapeChordPolyGuard
import PaperAlignment.ShapeChordPolyLost
import PaperAlignment.ShapeReadReceipts

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance chordPolyInsertOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open TwoLoop.Physical (obs)
open Outer Outer.Residual Outer.Residual.Touch
open Gauge.Shot (scalarMove waveAt)
open scoped ComplexConjugate
local notation "𝒘" => Seed.copy W 0
local notation "ρ" => segment φ ψ r₀.val r₀.property
local notation "F₀" => shapeFull φ ψ (𝒘) h.data.i (c₀) h.data.g


theorem full_lost {σ a R M : ℝ} (ht : (c₀).S = σ^2) (hs : σ ≤ 1) (hs' : 0 < σ)
    (ha : |a| ≤ 1) (hM : M ≤ R)
    (h₁ : Receipt (Seed.product P) (σ^2) R (fun z => (signedMask p h z:ℂ)))
    (h₂ : Receipt (Seed.product P) (σ^2) R (fun z => (p.velocityMode h (scalarMove σ) z:ℂ)))
    (h₃ : RMS (Seed.product P) ((E₀)ᶜ.indicator ((F₀) a)) M) :
    Receipt (Seed.product P) (c₀).S (10*R) (fun z =>
      (F₀) a z - (maskedDirection p h σ a z:ℂ)) := by
  have hh := Receipt.rms h₃ (sq_nonneg σ) (pow_le_one₀ hs'.le hs)
  rw [ht]
  refine (h₁.lost h₂ hh ha (sq_nonneg σ) (by linarith only [hM])).same ?_
  refine .of_forall fun z => ?_
  have hd : p.velocityMode h (scalarMove σ) z =
      (E₀).indicator (fun z => (p.insertionAt h (scalarMove σ) 0 z).re) z := rfl
  by_cases hz : z ∈ (E₀)
  · simp only [signedMask,hd,maskedDirection,indicator_of_mem hz,
      indicator_of_not_mem (show z ∉ (E₀)ᶜ from not_not.mpr hz),signed_actual p h ht a z]
    ring
  · simp only [signedMask,hd,maskedDirection,indicator_of_not_mem hz,
      indicator_of_mem (show z ∈ (E₀)ᶜ from hz),Complex.ofReal_zero,mul_zero,add_zero,sub_zero]

theorem start_receipt (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (hprof : m.Profiles)
    (B J : ℝ) (hu : β ≤ 1/100000000) :
    ∀ᶠ N in atTop, ∀ {A τ : ℝ} {F : ShapeGauges W φ ψ m B A} {r₀ : Shape} {w : Input}
    (hw : ∀ᶠ u in 𝓝 w, (F.pinned r₀).Room u) (f : Fit N A τ), w ∈ Plate β J A →
    let r := (F.pinned r₀).scheduled f hu (Nat.zero_le _)
    let σ := Tangent.Radii.radius N A τ 0
    let j := F.grid.firstFace (Real.log σ)
    let h := hw.self_of_nhds
    let v := h.contact r.bound r.arc
    h.Activation j (Real.exp (-β*A)) → (ν₀).real (h.safe j)ᶜ ≤ Real.exp (-100*A) →
    ∀ a : ℝ, |a| ≤ root N^(-79:ℤ) →
    let X := shapeFull φ ψ (Seed.copy W 0) h.data.i v h.data.g a
    Measurable X → Receipt (Seed.product P) v.S (10*root N^(-190:ℤ))
      (fun z => X z - (maskedDirection r h σ a z:ℂ)) := by
  filter_upwards [signed_receipts W φ ψ m hprof B J hu,
    shape_guard W φ ψ m B J hu,Shot.small_radii φ,Shot.short_exp (b:=1) zero_lt_one,
    grows.eventually (eventually_ge_atTop (1:ℝ))] with N he h₀ hS hh hx
  intro A τ F r₀ w hw f hp r σ j h v ha hE a h₁ X hX
  have hs : 0 < σ := f.pos (Nat.zero_le _)
  have ht := kinetic_start h r hs
  obtain ⟨hl,-⟩ := hS f
  obtain ⟨hu₁,hu₂⟩ := he hw f hp ha hE
  have hM : Real.exp (-A) ≤ root N^(-190:ℤ) := by
    simpa only [neg_one_mul] using (hh f.low).le.trans
      (zpow_le_zpow_right₀ hx (by decide : (-200:ℤ) ≤ -190))
  have h₁' : |a| ≤ 1 := h₁.trans (zpow_le_one_of_nonpos₀ hx (by decide))
  exact full_lost r h ht hl hs h₁' hM hu₁ hu₂ ((h₀ h f hp hE ht).2.2.2 h₁' hX)
end ShapeGauges
end Critical.Shield.Method.Vary
end