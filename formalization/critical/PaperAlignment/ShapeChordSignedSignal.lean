import PaperAlignment.ShapeChordPolarRead
import PaperAlignment.ShapeChordSymbol
import Critical.TangentFourthLines
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance chordSignedSignalOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Outer
open TwoLoop.Return.Difference.Fourth (Estimate even)


def signedInserted (z : ℕ → Ω) : I → ℝ :=
  (E₀).indicator (fun z k => (signedInsertion p h k z).re) z

theorem signed_signal_split (σ : ℝ) (z : ℕ → Ω) :
    p.signalAt h ψ z - p.signalAt h φ z - signedInserted p h z =
      fun k => signedResidual p h σ k z := by
  funext k
  have he : h.safe ((F.pinned r₀).grid.firstFace y) = (E₀) := rfl
  by_cases hz : z ∈ (E₀) <;>
    simp only [Pi.sub_apply,Gauge.Shot.signal_apply,he,signedInserted,signedResidual,
      indicator,hz,ite_true,ite_false,not_false_eq_true,Pi.zero_apply,signed_read] <;> ring

theorem signed_residual_fourth {σ t R : ℝ}
    (hψ : p.Signal h σ t ψ)
    (hφ : p.Signal h σ t φ)
    (hR : Outer.Block.Fourth (Seed.product P) Set.univ σ R (signedInserted p h)) :
    Outer.Block.Fourth (Seed.product P) Set.univ σ
      (t^(-127:ℤ)/σ^2+t^(-127:ℤ)/σ^2+R) (fun z k => signedResidual p h σ k z) := by
  unfold Gauge.Shot.Signal at hψ hφ
  exact ((hψ.sub hφ).sub hR).transfer (.of_forall fun z => signed_signal_split p h σ z)
end ShapeGauges
end Critical.Shield.Method.Vary
end