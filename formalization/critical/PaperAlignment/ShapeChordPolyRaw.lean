import PaperAlignment.ShapeChordPolySigns
import PaperAlignment.ShapeChordFlat
import PaperAlignment.ShapeChordBorn
import Critical.OriginBeamControl

/-! The initial sensor reads a genuinely masked shape response with
the two earlier insertions subtracted. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance chordPolyRawOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
open Outer Outer.Residual.Touch
open Gauge.Shot (scalarMove waveAt)
open scoped ComplexConjugate
local notation "𝒘" => Seed.copy W 0
local notation "ρ" => segment φ ψ r₀.val r₀.property
local notation "F₀" => shapeFull φ ψ (𝒘) h.data.i (c₀) h.data.g

def readDirection (σ a : ℝ) (z : ℕ → Ω) :=
  signedRead p h σ 0 z + a*p.responseAt h (scalarMove σ) 0 z

def maskedDirection (σ a : ℝ) := (E₀).indicator (readDirection p h σ a)

def signedMask := (E₀).indicator (fun z => (signedInsertion p h 0 z).re)

theorem real_core (η : UnitTorusMollifier) (z : ℕ → Ω) :
    core (𝒘) h.data.i (c₀) η h.data.g unitVector unitVector z =
      (p.freshQuad h η 0 z:ℂ) := by
  have he : conj (core (𝒘) h.data.i (c₀) η h.data.g unitVector unitVector z) =
      core (𝒘) h.data.i (c₀) η h.data.g unitVector unitVector z :=
    diagonal_real (symmNoise η (𝒘) h.data.i h.data.g z) _
  apply Complex.ext
  · rw [Complex.ofReal_re,core,Gauge.Shot.freshQuad,p.unit_wave,← inner_conj_symm,Complex.conj_re]
    rfl
  · exact (Complex.conj_eq_iff_im.mp he).trans (Complex.ofReal_im _).symm

theorem real_mass (z : ℕ → Ω) :
    massFull (c₀) z = -(p.massMode h z:ℂ) := by
  have he : conj (massFull (c₀) z) = massFull (c₀) z := by
    rw [massFull,map_mul,map_inv₀,Complex.conj_ofReal,inner_conj_symm]
  apply Complex.ext
  · rw [Complex.neg_re,Complex.ofReal_re,massFull,Gauge.Shot.massMode,
      Gauge.Shot.waveSquare,p.unit_wave,← Complex.ofReal_inv,Complex.re_ofReal_mul]
    ring
  · rw [Complex.conj_eq_iff_im.mp he,Complex.neg_im,Complex.ofReal_im,neg_zero]

theorem signed_actual {σ : ℝ} (ht : (c₀).S = σ^2) (a : ℝ) (z : ℕ → Ω) :
    (F₀) a z = (readDirection p h σ a z:ℂ) + ((signedInsertion p h 0 z).re:ℂ) +
      (a:ℂ)*((p.insertionAt h (scalarMove σ) 0 z).re:ℂ) := by
  rw [shapeFull,real_core p h,real_core p h,real_mass p h,readDirection,signed_read,p.scalar_response,
    Gauge.Shot.massMode,ht]
  simp only [Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_neg]
  ring

end ShapeGauges
end Critical.Shield.Method.Vary
end