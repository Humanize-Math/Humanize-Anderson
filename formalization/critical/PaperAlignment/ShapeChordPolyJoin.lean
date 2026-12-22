import PaperAlignment.ShapeChordPolyBridge
import PaperAlignment.ShapeChordPolyPlate
import PaperAlignment.ShapeChordPolyInsert
import PaperAlignment.ShapeChordPolySeed
import PaperAlignment.ShapeChordPolyFace

/-! Uniform comparison with the differentiated physical polynomial at a
mass-centered shape direction.  The interpolation point is selected
after the large parameters. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance chordPolyJoinOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 360000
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


open Outer.Residual.Touch

theorem start_compare (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (hprof : m.Profiles)
    (B J : ℝ) (hu : β ≤ 1/100000000) :
    ∀ᶠ N in atTop, ∀ {A τ : ℝ} {F : ShapeGauges W φ ψ m B A} {r₀ : Shape} {w : Input}
    (hw : ∀ᶠ u in 𝓝 w, (F.pinned r₀).Room u) (f : Fit N A τ)
    (U : ℕ → Bloc → (ℕ → Ω) → Op), w ∈ Plate β J A → w.2.1.2.1^2 * N ≤ 64 →
    let σ := Tangent.Radii.radius N A τ 0
    let j := F.grid.firstFace (Real.log σ)
    let h := hw.self_of_nhds
    let g := w.2.1.2.1
    let T := (shapeSensor hw f hu U).rows
    h.Activation j (Real.exp (-β*A)) → (ν₀).real (h.safe j)ᶜ ≤ Real.exp (-100*A) →
    ∀ a, |a| ≤ root N^(-79:ℤ) → T.m 0 (1,a,0,0) = 0 →
    let M := startMass h h.cube (σ^2) a
    let V := startVariance h h.cube (σ^2) a
    1 ≤ stretch N A τ (-w.1) ∧ |Six.rate M r₀.val| ≤ g^2 ∧
      |T.b 0 (1,a,0,0)-Six.rate V r₀.val| ≤ (g^2)^2 := by
  filter_upwards [start_square W φ ψ m hprof B J hu,
    start_receipt W φ ψ m hprof B J hu,start_fee W φ ψ φ m hprof B J hu,
    start_fee W φ ψ ψ m hprof B J hu,grows.eventually (eventually_ge_atTop (100:ℝ)),
    grows.eventually (eventually_ge_atTop (Real.exp 1))] with N hX hF h₁ h₂ hx he
  intro A τ F r₀ w hw f U hp hq σ j h g T ha hE a ha' hm M V
  let r := (F.pinned r₀).scheduled f hu (Nat.zero_le _)
  let v := h.contact r.bound r.arc
  let ℓ := stretch N A τ (-w.1)
  have ht : v.S = σ^2 := kinetic_start h r (f.pos (Nat.zero_le _))
  have hn := zero_lt_one.trans f.positive
  obtain ⟨hl,hh⟩ := Plate.limits hp (hn.le.trans f.low)
  have hc : h.data.g = g := (values h.pos w.2.1 h.inside).2.1
  have hg : 0 < g := h.data.g_positive.trans_eq hc
  have hg' : h.data.g^2*root N^100 ≤ 64 := by rw [hundred hn,hc]; exact hq
  have hs : Small (root N) g ℓ := Tangent.Origin.small f hl hh (by linarith only [hx]) he hg hq
  have hi : 1 ≤ 2*h.data.g*root N^50 := by rw [hc];exact inverse_strength hp f hg
  obtain ⟨hU,hI,hM,hb⟩ := start_moments hw f hu U a hm
  obtain ⟨h₃,h₄⟩ := hX hw f hp hq ha
  have hr := field_compare φ ψ (Seed.copy W 0) h.data.i v h.data.g h.data.c a
    r₀.property h.cube rfl hx hs.lower hs.upper h.data.g_positive hg' hi ha' h₃ h₄ hU hI hM
    (h₁ h f hp ha) (h₂ h f hp ha) (hF hw f hp ha hE a ha')
  change |Six.rate (startMass h h.cube v.S a) r₀.val| ≤ h.data.g^2 ∧
      |2 * (∫ z, r.centeredMode h z * maskedDirection r h σ a z ∂ν₀) -
        Six.rate (startVariance h h.cube v.S a) r₀.val| ≤ (h.data.g^2)^2 at hr
  rw [ht,hc] at hr
  unfold T
  rw [hb]
  exact ⟨hs.lower,hr⟩
end ShapeGauges
end Critical.Shield.Method.Vary
end