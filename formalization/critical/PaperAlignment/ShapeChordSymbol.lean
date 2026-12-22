import PaperAlignment.ShapeChordRows
import Critical.AnnulusPointObserved

/-! The even shape symbol is precisely the released symbol of the
integrated physical response. No reference change is used. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance chordSymbolOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 430000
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
open Gauge.Shot (factorAt)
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

open TwoLoop.Return.Difference
open TwoLoop.Physical (obs)

def paired (σ : ℝ) : Bloc →ₗ[ℝ] (I → ℝ) :=
  Fourth.even.comp (spectrum p h hw σ)

theorem paired_apply (σ : ℝ) (X : Bloc) :
    paired p h hw σ X = Fourth.even (spectrum p h hw σ X) := rfl

theorem paired_project (σ : ℝ) (X : Bloc) :
    Match.project (paired p h hw σ X) = kineticRow p h hw σ X :=
  Fourth.even_project _

theorem paired_zero (σ : ℝ) (X : Bloc) :
    (c₀).S * paired p h hw σ X 0 = massRow p h hw σ X := by
  rw [massRow_eq,paired_apply,Fourth.even_zero]

def expected (σ : ℝ) (X : Bloc) :=
  ∫ z in h.safe (k₀), physicalMap p h σ z X ∂ν₀

theorem paired_released (σ : ℝ) (X : Bloc) :
    paired p h hw σ X =
      Reading.released h.data.G (c₀).S (expected p h σ X) := by
  have he (k : Grid 4) : spectrum p h hw σ X k =
      p.factorAt h k * obs k (expected p h σ X) := by
    change p.factorAt h k * (∫ z in h.safe (k₀), obs k (physicalMap p h σ z X) ∂ν₀) = _
    rw [expected,← (obs k).integral_comp_comm (finite_physical p h hw σ X)]
  funext k
  rw [paired_apply,Fourth.even_apply,he,he,factorAt,factorAt,TwoLoop.Physical.symbol_even,
    Reading.released,Reading.raw,div_pow,Contact.base]
  ring


end ShapeGauges
end Critical.Shield.Method.Vary
end