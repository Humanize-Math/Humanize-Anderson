import PaperAlignment.ShapeSolveRecords
import Critical.TangentFlowGuardReal

/-! The discarded upper event is controlled by one second moment of the incoming shape jet. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance solveGuardOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


local notation "atStep" => F.grid.logPoint (j+1)
local notation "history" => shapeRecords h σ X
local notation "ref" => Readout.reference h.data
open Tangent.Even

def shapeGap (σ : ℝ) (X : Bloc) (j : ℕ) (i k : Grid 4) :=
  Cubic.commonGap (h.safe (j+1)) (shapeRecords h σ X (j+1) (F.grid.logPoint (j+1)) i k)
    (shapeRecords h σ X j (F.grid.logPoint (j+1)) i k)

include hw in
theorem shape_guard (hj : j < F.grid.k)
    (hQ : 40 ≤ Real.exp A)
    (hU : Cubic.ColumnBounds (ref) (atStep) (h.fixedField j) (Real.exp A))
    (hV : Cubic.ColumnBounds (ref) (atStep) (h.fixedField (j+1)) (Real.exp A))
    (he : (ν₀).real (h.safe (j+1))ᶜ ≤ Real.exp (-(crudePrice m + 2)*A))
    (hL : 0 ≤ H) (hv : ‖X.2.2.2‖ ≤ Real.exp (13*A)*H)
    (hb : Bound ν₀ 2 ((h.safe j).indicator (inputJet h σ X j))
      (Real.exp ((historyExponent m+27)*A)*H)) :
    Cubic.Guard ν₀ (h.safe (j+1)) (history j (atStep))
      (history (j+1) (atStep)) (shapeGap h σ X j) (atStep) A H := by
  let v := arcDirectionAt σ w.2.1.2.1 X
  have h₀ := h.active hj.le (F.grid.arc_right j)
  have h₁ := h.active hj (F.grid.arc_left (j+1))
  refine ⟨hQ,hU.start,fun _ _ => rfl,h.safe_meas hj,
    h₀.admissible (v:=v.2.1) (h.safe_meas hj.le) (finite_inputJet h hw hj.le σ X),
    h₁.admissible (v:=v.2.1) (h.safe_meas hj) (finite_inputJet h hw hj σ X),
    fun _ _ hk z => hU.ordinary h₀ z hk,fun _ _ hk z => hV.ordinary h₁ z hk,?_,?_⟩
  · intro i k z hz
    change ⟪Cubic.wave (ref) (h.fixedField (j+1)) (atStep) z (e i),
      (h.safe (j+1)).indicator (fun x => Cubic.drive (ref) v.2.1 (inputJet h σ X (j+1) x)
        (atStep) (Cubic.analytic (ref) (h.fixedField (j+1)) (atStep) x) k) z⟫_ℂ = 0
    rw [Set.indicator_of_not_mem hz,inner_zero_right]
  have hc : 108+2*historyExponent m ≤ crudePrice m := le_max_right _ _
  have ht : (ν₀).real (h.safe (j+1))ᶜ ≤ Real.exp (-(110+2*historyExponent m)*A) :=
    he.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (by linarith only [hc]) F.pos.le))
  exact hU.exception h₀ F.pos (historyExponent_nonneg m) (h.safe_meas hj) ht hL
    (v:=v.2.1) hv hb

end ShapeGauges
end Critical.Shield.Method.Vary
