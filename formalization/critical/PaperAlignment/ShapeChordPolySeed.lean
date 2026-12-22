import PaperAlignment.ShapeChordPolyItems
import PaperAlignment.ShapeReadPilot
import Critical.OriginReadBound

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance chordPolySeedOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 300000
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
open Outer Outer.Residual.Touch
open Gauge.Shot (scalarMove waveAt)
open scoped ComplexConjugate
local notation "𝒘" => Seed.copy W 0
local notation "ρ" => segment φ ψ r₀.val r₀.property



open Trajectory (centeredRead)
open Outer.Residual
theorem start_diag (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (i : Cutoff) (s g c : ℝ)
    {G G' : KineticMatrix} (h : G = G') (hQ : matrixCube G (1/8)) (hQ' : matrixCube G' (1/8)) :
    diagValue φ W i hQ s g (g^2) c 0 = diagValue φ W i hQ' s g (g^2) c 0 := by
  subst G'
  rfl

theorem start_square (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (hprof : m.Profiles)
    (B J : ℝ) (hu : β ≤ 1/100000000) :
    ∀ᶠ N in atTop, ∀ {A τ : ℝ} {F : ShapeGauges W φ ψ m B A} {r₀ : Shape} {w : Input}
    (hw : ∀ᶠ u in 𝓝 w, (F.pinned r₀).Room u) (f : Fit N A τ), w ∈ Plate β J A →
    w.2.1.2.1^2 * N ≤ 64 →
    let r := (F.pinned r₀).scheduled f hu (Nat.zero_le _)
    let σ := Tangent.Radii.radius N A τ 0
    let j := F.grid.firstFace (Real.log σ)
    let h := hw.self_of_nhds
    let v := h.contact r.bound r.arc
    let ℓ := stretch N A τ (-w.1)
    let X := r.centeredMode h
    let g := h.data.g
    let Y := diagValue (segment φ ψ r₀.val r₀.property) (Seed.copy W 0) h.data.i h.cube v.S g (g^2) h.data.c 0
    h.Activation j (Real.exp (-β*A)) →
    SquareBound (ν₀) X (2*g) ∧ SquareBound (ν₀)
      (fun z => (X z:ℂ)-Trajectory.centeredRead (Seed.product P) Y z) (root N*(g*ℓ^2)^4/16) := by
  filter_upwards [segment_pilot W φ ψ m hprof B J hu,
    segment_read_cost W φ ψ m hprof B J hu] with N h₁ h₂
  intro A τ F r₀ w hw f hp hq r σ j h v ℓ X g Y ha
  have hc : h.data.g = w.2.1.2.1 := (values h.pos w.2.1 h.inside).2.1
  have hg := h.data.g_positive.trans_eq hc
  have hG : h.data.G = G w.2.1 := (values h.pos w.2.1 h.inside).2.2
  have hQ : matrixCube (G w.2.1) (1/8) := hG ▸ h.cube
  have hi : h.data.i.ε = Real.exp (-(-w.1)) := record_scale h.pos w.2.1
  have ht : (Real.exp (-(-w.1))*ℓ)^2 = v.S := by
    rw [kinetic_start h r (f.pos (Nat.zero_le _))]
    unfold ℓ stretch
    rw [mul_div_cancel₀ _ (Real.exp_pos _).ne']
  have he : Y = field (Seed.copy W 0) (segment φ ψ r₀.val r₀.property) hQ
      (Real.exp (-(-w.1))) ℓ w.2.1.1 w.2.1.2.1 0 0 0 := by
    rw [Tangent.Origin.read_field (Seed.copy W 0) _ h.data.i v hQ hi ht hg]
    unfold Y g
    rw [hc,show h.data.c = w.2.1.1 from (values h.pos w.2.1 h.inside).1]
    exact start_diag (Seed.copy W 0) (segment φ ψ r₀.val r₀.property) h.data.i v.S
      w.2.1.2.1 w.2.1.1 hG h.cube hQ
  rw [he]
  unfold g
  rw [hc]
  exact ⟨(h₁ r₀.property hw f hp hg hq ha).size,
    h₂ r₀.property (F.pinned r₀) hw f hp ha hQ 0 0⟩
end ShapeGauges
end Critical.Shield.Method.Vary
end