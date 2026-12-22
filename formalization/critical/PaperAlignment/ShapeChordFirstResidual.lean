import PaperAlignment.ShapeChordWaveRate
import PaperAlignment.ShapeChordWaveBill
import PaperAlignment.ShapeChordUniformWaves
import PaperAlignment.ShapeChordPolarRead
import PaperAlignment.ShapeChordFirstScalar

/-! The pure shape kinetic column minus its true signed Born term. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance chordFirstResidualOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Tangent.Origin

theorem kinetic_start {σ : ℝ} (p' : (F.pinned r₀).Shot (Real.log σ)) (hs : 0 < σ) :
    (h.contact p'.bound p'.arc).S = σ^2 := by
  change Real.exp (-(-Real.log σ))^2 = _
  rw [neg_neg,Real.exp_log hs]

theorem first_residual (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (B J : ℝ) (hu : β ≤ 1/100000000) :
    ∀ᶠ N in atTop, ∀ {A τ : ℝ} {F : ShapeGauges W φ ψ m B A} {r₀ : Shape} {w : Input}
    (hw : ∀ᶠ u in 𝓝 w, (F.pinned r₀).Room u) (f : Fit N A τ),
    w ∈ Plate β J A →
    let σ := Tangent.Radii.radius N A τ 0
    let j := F.grid.firstFace (Real.log σ)
    let h := hw.self_of_nhds
    let r := (F.pinned r₀).scheduled f hu (Nat.zero_le _)
    h.Activation j (Real.exp (-β*A)) → (ν₀).real (h.safe j)ᶜ ≤ Real.exp (-A) →
    ‖kineticRow r h hw σ (1,0,0,0) - h.data.g^2 •
      Match.project (signedMode φ ψ r₀.val h.data.i.ε (σ^2) h.data.G)‖ ≤ (root N)^(-104:ℤ) := by
  have hb : β ≤ 1 := by linarith only [hu]
  filter_upwards [Room.segment_wave_averaged W φ ψ ψ m B J q.beta,
    Room.segment_wave_averaged W φ ψ φ m B J q.beta,Room.signed_bill W ψ m B J hb,
    Room.signed_bill W φ m B J hb,Room.signed_bill_rate W m B,Shot.small_radii φ]
    with N he he' h₁ h₂ h₃ hS
  intro A τ F r₀ w hw f hp σ j h r ha hv
  have hs : 0 < σ := f.pos (Nat.zero_le _)
  have ht := kinetic_start h r hs
  have hj : j < F.grid.k := Shot.initial_index f hu (F.pinned r₀)
  obtain ⟨hl,hm,-⟩ := hS f
  have hh : F.grid.t j ≤ σ^2 := (F.grid.onArc hj.le r.arc).before.trans_eq ht
  have hx := signed_project r h hw hj hs hl hm ht
    (he (u:=r₀) h hp f hj r.arc ha hv ht)
    (he' (u:=r₀) h hp f hj r.arc ha hv ht)
    (h₁ h hp f j hj hh hl ha) (h₂ h hp f j hj hh hl ha)
  rw [ht] at hx
  exact hx.trans (h₃ (F.pinned r₀) f j hj hh)

end ShapeGauges
end Critical.Shield.Method.Vary
end