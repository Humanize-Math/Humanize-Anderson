import PaperAlignment.ShapeChordRows
import Critical.TangentThirdSample

/-! The frequency channels are evaluated on the same random field,
with the stopped velocity in both frequency slots. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance chordChannelsOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Cubic (System)
open scoped ComplexConjugate

def channels (σ : ℝ) : System (ℕ → Ω) Bloc where
  sample i j z := Gauge.Shot.channel i j ((c₀).field z)
  change i j := LinearMap.pi fun z => by
    classical
    exact if z ∈ E₀ then ((p.adjust h i j) • (Gauge.Shot.channel i j).toLinearMap).comp
      (physicalMap p h σ z) else 0

theorem change_apply (σ : ℝ) (i j : I) (X : Bloc) (z : ℕ → Ω) :
    (channels p h σ).change i j X z =
      (E₀).indicator (fun z => p.adjust h i j • Gauge.Shot.channel i j (physicalMap p h σ z X)) z := by
  classical
  by_cases hz : z ∈ E₀ <;>
    simp [channels,hz]


theorem sample_zero (σ : ℝ) (z : ℕ → Ω) :
    (channels p h σ).sample 0 0 z = (Match.constantMode (c₀) z:ℂ) :=
  p.sample_zero h σ z

include hw in
theorem channels_good (σ : ℝ) : (channels p h σ).Good (ν₀) := by
  constructor
  · exact (p.channels_good h σ hw).values
  · intro i j X
    have hi := (Gauge.Shot.channel i j).integrable_comp (finite_physical p h hw σ X)
    rw [show (channels p h σ).change i j X = _ from funext (change_apply p h σ i j X)]
    exact (integrable_indicator_iff (h.safe_meas p.bound)).mpr (hi.smul _)

end ShapeGauges
end Critical.Shield.Method.Vary
end