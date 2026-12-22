import PaperAlignment.ShapeSolveResult
import PaperAlignment.ShapeChordAdmissible
import Critical.TangentFlowAssessment

/-! On every physical arc the new shape jet is an incoming potential.
All undifferentiated channels stay exactly the channels of the pinned gauge. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance solveRecordsOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def arcDirectionAt (σ g : ℝ) (x : Bloc) : Input :=
  (0,(x.2.1/σ^2,x.2.2.1/(2*g),x.2.2.2),0)

def inputJet (σ : ℝ) (X : Bloc) (j : ℕ) (z : ℕ → Ω) :=
  let v := arcDirectionAt σ w.2.1.2.1 X
  h.velocity v z (h.shapeJet φ ψ v X.1 z) j

def shapeRecords (σ : ℝ) (X : Bloc) (j : ℕ) :=
  Cubic.readings (Readout.reference h.data) (h.fixedField j)
    (arcDirectionAt σ w.2.1.2.1 X).2.1 (h.safe j) (inputJet h σ X j)

include hw in
theorem finite_inputJet (hj : j ≤ F.grid.k) (σ : ℝ) (X : Bloc) :
    IntegrableOn (inputJet h σ X j) (h.safe j) ν₀ := by
  have he := finite_velocity h hw (arcDirectionAt σ w.2.1.2.1 X) X.1 rfl hj
    (by decide : (1:ℕ) ≠ 0)
  rw [Nat.cast_one] at he
  exact memLp_one_iff_integrable.mp he

theorem balanced_shape (hm : MovingProbes m) (hj : j ≤ F.grid.k)
    (hy : y ∈ F.grid.arc j) (σ : ℝ) (X : Bloc) :
    Cubic.Balanced ν₀ (shapeRecords h σ X j y) := by
  have hb := h.records_balanced hm σ X hj hy
  exact ⟨hb.one,hb.two,hb.three⟩

include hw in
theorem shape_signal (hm : MovingProbes m) (hj : j ≤ F.grid.k)
    (hy : y ∈ F.grid.arc j) (σ : ℝ) (X : Bloc) (k : Grid 4) :
    HasDerivAt (fun u => Cubic.paired ν₀ (shapeRecords h σ X j u) k)
      (Cubic.force ν₀ (Readout.reference h.data) y (shapeRecords h σ X j y) k) y :=
  (h.active hj hy).paired_deriv (h.safe_meas hj) (finite_inputJet h hw hj σ X)
    (balanced_shape h hm hj hy σ X) k

include hw in
theorem shape_segment (hm : MovingProbes m) {r t : ℝ} {i : ℕ} {J : ℕ → ℝ}
    (hi : r ∈ F.grid.arc i) (hj : t ∈ F.grid.arc j)
    (hs : r ≤ t) (hn : i ≤ j) (hk : j ≤ F.grid.k)
    (hf : ∀ l ∈ Set.Icc i j, ∀ b ∈ F.grid.arc l, b ∈ Set.Icc r t →
      Room.RowBounds (shapeRecords h σ X l b) R g H M b P)
    (hc : ∀ l ∈ Set.Ico i j, let x := F.grid.logPoint (l+1)
      Cubic.Change ν₀ g H x (shapeRecords h σ X l x) (shapeRecords h σ X (l+1) x) (J l)) :
    Cubic.Route ν₀ R g H M r (shapeRecords h σ X i r) t (shapeRecords h σ X j t)
      (Cubic.fare J i j r t) := by
  refine Cubic.mesh_route (Y:=shapeRecords h σ X) (a:=Readout.reference h.data)
    F.grid.logPoint_mono hi hj hs hn ?_ hc
  intro l hl x y hxy h₁ h₂
  refine Cubic.arc_smooth hxy (h.safe_meas (hl.2.trans hk))
    (finite_inputJet h hw (hl.2.trans hk) σ X) (fun _ hu => h.active (hl.2.trans hk) (h₁ hu)) ?_
  intro z hz
  have he := hf l hl z (h₁ hz) (h₂ hz)
  exact ⟨balanced_shape h hm (hl.2.trans hk) (h₁ hz) σ X,he.rows,he.zero,he.zero'⟩

end ShapeGauges
end Critical.Shield.Method.Vary
