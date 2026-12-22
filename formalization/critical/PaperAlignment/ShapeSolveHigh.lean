import PaperAlignment.ShapeSolveFee
import PaperAlignment.ShapeSolveAccount
import PaperAlignment.ShapeSolveGuard

/-! A coarse history bound for the discarded events. Both original mollifiers enter explicitly. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance solveHighOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 725000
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

open Tangent Gauge.Shot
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



variable {σ g H M R : ℝ} {X : Bloc}


open Tangent.Even
open scoped ENNReal


theorem shape_jet_high {n : ℕ} (hn : 0 < n)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) :
    ∀ᶠ A in atTop, ∀ {F : ShapeGauges W φ ψ m B A} {r₀ : Shape} {w : Input}
      (h : (F.pinned r₀).Room w), (∀ᶠ u in 𝓝 w, (F.pinned r₀).Room u) →
      A/2 ≤ -w.1 → ∀ {j}, j ≤ F.grid.k → ∀ σ X,
      Bound ν₀ n ((h.safe j).indicator (inputJet h σ X j))
        (Real.exp (historyExponent m*A)*feeCap h (arcDirectionAt σ w.2.1.2.1 X) X.1) := by
  filter_upwards [Room.sample_high hn φ W,Room.sample_high hn ψ W]
    with A ha hb F r₀ w h hw hL j hj σ X
  have he : h.data.i.length = -w.1 := record_length h.pos w.2.1
  have hl := hL.trans_eq he.symm
  have hh := he.le.trans h.hi
  exact shape_velocity_fee h hw hn hj (ha _ hl hh) (hb _ hl hh)
    (arcDirectionAt σ w.2.1.2.1 X) X.1 rfl

end ShapeGauges
end Critical.Shield.Method.Vary
