import PaperAlignment.ShapeChordAdmissible
import PaperAlignment.ShapeChordPhysical

/-! Three physical rows in the shape direction.  Kinetic readings
use the reciprocal external factors at each measured frequency. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance chordRowsOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
open Gauge.Shot (finite_sandwich)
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

open Tangent.Match
open TwoLoop.Physical (obs)

include hw in
theorem finite_physical (σ : ℝ) (X : Bloc) :
    IntegrableOn (fun z => physicalMap p h σ z X) (E₀) ν₀ := by
  let v := directionAt σ w.2.1.2.1 X
  have hb : StronglyMeasurable (c₀).b.V := by
    have hh := (F.pinned r₀).potential_meas (F.grid.firstFace y) w
    rw [funext (h.potential (F.grid.firstFace y))] at hh
    exact hh
  have hi := (finite_velocity h hw v X.1 rfl p.bound (n:=2) (by decide)).integrable (by norm_num)
  exact finite_sandwich (c₀) hb (fun z => h.bounded p.bound (restore W z)) hi v.2.1

variable (σ : ℝ)

def spectrum : Match.Velocity MatrixData →ₗ[ℝ] (Grid 4 → ℝ) :=
  LinearMap.pi fun k => p.factorAt h k •
    Tangent.Match.average (T := physicalMap p h σ) (μ := (ν₀).restrict (E₀))
      (finite_physical p h hw σ) k

def massRow : Row MatrixData :=
  (c₀).S • Tangent.Match.average (T := physicalMap p h σ) (μ := (ν₀).restrict (E₀))
    (finite_physical p h hw σ) 0

def kineticRow : Match.Velocity MatrixData →ₗ[ℝ] MatrixData :=
  Tangent.Match.project.comp (spectrum p h hw σ)

def varianceRow : Row MatrixData :=
  Tangent.Match.variance (T := physicalMap p h σ) (μ := (ν₀).restrict (E₀)) (c₀) ν₀
    (div_nonneg q.setup.bound (F.pinned r₀).startTime_pos.le)
    (fun z => h.bounded p.bound (restore W z)) (finite_physical p h hw σ)

theorem massRow_eq (x : Match.Velocity MatrixData) :
    massRow p h hw σ x = (c₀).S * spectrum p h hw σ x 0 := by
  rw [spectrum,LinearMap.pi_apply,p.factorAt_zero,one_smul]
  rfl

theorem varianceRow_eq (x : Match.Velocity MatrixData) :
    varianceRow p h hw σ x =
      2 * ∫ z in (E₀), (Tangent.Match.constantMode (c₀) z - ∫ u, Tangent.Match.constantMode (c₀) u ∂ν₀) *
        obs 0 (physicalMap p h σ z x) ∂ν₀ :=
  Tangent.Match.centered (T := physicalMap p h σ) (μ := (ν₀).restrict (E₀)) (c₀) ν₀
    (div_nonneg q.setup.bound (F.pinned r₀).startTime_pos.le)
    (fun z => h.bounded p.bound (restore W z)) (finite_physical p h hw σ) x

end ShapeGauges
end Critical.Shield.Method.Vary
end