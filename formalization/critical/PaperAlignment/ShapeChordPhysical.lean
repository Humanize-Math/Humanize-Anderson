import PaperAlignment.ShapeChordLinear
import PaperAlignment.ShapeChordFace
import Critical.PivotRows

/-! The exact linearized response of a physical contact, with the
shape coordinate replacing the cutoff coordinate. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance chordPhysicalOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 140000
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


def directionAt (σ g : ℝ) : Bloc →ₗ[ℝ] (Input) where
  toFun x := (0,(x.2.1/σ^2,x.2.2.1/(2*g),x.2.2.2),0)
  map_add' x y := by
    refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ (Prod.ext ?_ rfl)) ?_) <;>
      simp [add_div]
  map_smul' t v := by
    refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ (Prod.ext ?_ rfl)) ?_) <;>
      simp [mul_div_assoc]

theorem shapeJet_shift (v v' : Input) (l l' r : ℝ) (z : ℕ → Ω) :
    h.shapeJet φ ψ (v + r • v') (l + r*l') z =
      h.shapeJet φ ψ v l z + r • h.shapeJet φ ψ v' l' z := by
  simp only [Room.shapeJet,show (v + r • v').2.1.1 = v.2.1.1 + r*v'.2.1.1 from rfl,
    show (v + r • v').2.1.2.1 = v.2.1.2.1 + r*v'.2.1.2.1 from rfl,
    smul_eq_mul,add_smul,mul_smul,map_sub,map_add,map_smul,smul_sub]
  abel

def jointResponse (σ : ℝ) (z : ℕ → Ω) (X : Bloc) :=
  let v := directionAt σ w.2.1.2.1 X
  sandwich (c₀) z v.2.1 (h.velocity v z (h.shapeJet φ ψ v X.1 z) (k₀))

theorem joint_shift (σ : ℝ) (z : ℕ → Ω) (X Y : Bloc) (r : ℝ) :
    jointResponse p h σ z (X+r • Y) =
      jointResponse p h σ z X + r • jointResponse p h σ z Y := by
  let a := directionAt σ w.2.1.2.1 X
  let b := directionAt σ w.2.1.2.1 Y
  let D := h.shapeJet φ ψ a X.1 z
  let E := h.shapeJet φ ψ b Y.1 z
  have he : directionAt σ w.2.1.2.1 (X+r • Y) = a + r • b := by rw [map_add,map_smul]
  dsimp only [jointResponse]
  rw [he,show (X+r • Y).1 = X.1+r*Y.1 from rfl,
    shapeJet_shift h a b X.1 Y.1 r z,h.velocity_shift (j:=k₀) z p.bound a b D E r]
  exact sandwich_shift (c₀) z a.2.1 b.2.1 r (h.velocity a z D (k₀)) (h.velocity b z E (k₀))

def physicalMap (σ : ℝ) (z : ℕ → Ω) : Bloc →ₗ[ℝ] Op where
  toFun := jointResponse p h σ z
  map_add' X Y := by simpa only [one_smul] using joint_shift p h σ z X Y 1
  map_smul' t X := by
    have hh := joint_shift p h σ z 0 X t
    have hz := joint_shift p h σ z 0 0 1
    simp only [one_smul,add_zero] at hz
    have h₀ := add_left_cancel ((add_zero (jointResponse p h σ z 0)).trans hz)
    rw [zero_add,← h₀,zero_add] at hh
    exact hh

end ShapeGauges
end Critical.Shield.Method.Vary
end