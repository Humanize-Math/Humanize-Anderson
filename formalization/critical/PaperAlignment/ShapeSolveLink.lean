import PaperAlignment.ShapeSolveRecords
import PaperAlignment.ShapeChordChannels

/-! Identification of both values and shape derivatives on every mode pair. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance solveLinkOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


theorem arcDirection_eq (σ g : ℝ) (X : Bloc) : arcDirectionAt σ g X = directionAt σ g X := rfl

theorem velocity_vector {σ g : ℝ} (hσ : 0 < σ) (hg : 0 < g) (u : State) :
    directionAt σ g (Match.ShapeSolve.vector σ g u) = (0,u,0) := by
  simp only [directionAt,LinearMap.coe_mk,AddHom.coe_mk,Match.ShapeSolve.vector,
    mul_div_cancel_left₀ _ (sq_pos_of_pos hσ).ne',mul_div_cancel_left₀ _ (by positivity : 2*g ≠ 0)]

omit [MeasurableSpace Ω] in
private theorem equal_shape_slots {u v : Cubic.Slot (ℕ → Ω)}
    (h₁ : u.value = v.value) (h₂ : u.tangent = v.tangent) : u = v := by
  cases u; cases v; congr

theorem shape_records_eq (σ : ℝ) (X : Bloc) :
    shapeRecords h σ X k₀ y = (channels p h σ).channels X := by
  let c := h.contact p.bound p.arc
  let v := arcDirectionAt σ w.2.1.2.1 X
  let D := inputJet h σ X (k₀)
  have he (i j : I) (z : ℕ → Ω) := flow_read c (h.safe k₀) D v.2.1 i j z
  have hv : -c.s = y := neg_neg _
  have hs (z) := c.arc_field z
  funext i j
  apply equal_shape_slots
  · funext z
    change ⟪e i,arcPotential c.a c.b y z (e j)⟫_ℂ = ⟪e i,c.field z (e j)⟫_ℂ
    rw [← hv,hs]
  funext z
  change (Cubic.readings c.a c.b.V v.2.1 (h.safe k₀) D y i j).tangent z =
    (channels p h σ).change i j X z
  have hx := he i j z
  rw [hv] at hx
  rw [change_apply]
  exact hx

end ShapeGauges
end Critical.Shield.Method.Vary
