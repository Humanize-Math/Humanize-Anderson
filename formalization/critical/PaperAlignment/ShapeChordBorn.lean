import PaperAlignment.ShapeChordRows
import Critical.OriginJetResponse

/-! First-order signed insertion and its two genuine Born terms. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance chordBornOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
open Gauge.Shot (factor_response waveAt testingAt deltaC)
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

open TwoLoop.Physical (obs)
open Outer.Start
open scoped ENNReal

open TwoLoop.Physical Outer.Modulation
local notation "H" => UnitTorusL2
local notation "D₀" => h.shapeJet φ ψ 0 1

theorem source_signed (z : ℕ → Ω) :
    (D₀) z = -(h.fresh ψ z - h.fresh φ z) := by
  have he : h.data.g = w.2.1.2.1 := (values h.pos w.2.1 h.inside).2.1
  simp [Room.shapeJet, Room.fresh, he, shapeSource]

def signedInsertion (k : I) (z : ℕ → Ω) :=
  ⟪h.chordEarlier (k₀) 0 (D₀) z (waveAt (c₀) z k : H),(waveAt (c₀) z k : H)⟫_ℂ

def signedRead (σ : ℝ) (k : I) (z : ℕ → Ω) :=
  p.factorAt h k * obs k (physicalMap p h σ z (1,0,0,0))

theorem signed_read (σ : ℝ) (k : I) (z : ℕ → Ω) :
    signedRead p h σ k z =
      p.freshQuad h ψ k z - p.freshQuad h φ k z - (signedInsertion p h k z).re := by
  have h₀ : directionAt σ w.2.1.2.1 (1,0,0,0) = 0 := by
    simp [directionAt]
  have he : physicalMap p h σ z (1,0,0,0) =
      Gauge.Shot.sandwich (c₀) z 0 (h.velocity 0 z ((D₀) z) (k₀)) := by
    change jointResponse p h σ z (1,0,0,0) = _
    dsimp only [jointResponse]
    rw [h₀]
    rfl
  have hf (f : UnitTorusDomain) : kineticJet 0 f = 0 := by
    have hh := kineticJet_bound 0 f
    have hv : Trajectory.Body.kinetic 0 = 0 := rfl
    rw [hv,norm_zero,mul_zero,zero_mul] at hh
    exact norm_le_zero_iff.mp hh
  rw [signedRead,he]
  change ((c₀).base^2/(Gauge.Shot.shortAt (c₀) k)^2)*obs k _ = _
  rw [factor_response,h.chord_split (k₀) 0 (D₀) z,source_signed h z,testingAt,hf,zero_add]
  simp only [Gauge.Shot.freshQuad,signedInsertion,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.neg_apply,ContinuousLinearMap.sub_apply,inner_add_left,inner_sub_left,
    inner_neg_left,Complex.add_re,Complex.sub_re,Complex.neg_re]
  ring

def signedResidual (σ : ℝ) (k : I) (z : ℕ → Ω) :=
  (E₀).indicator (signedRead p h σ k) z - 2*(p.bornQuad h ψ k z - p.bornQuad h φ k z)

theorem signed_split (σ : ℝ) (k : I) (z : ℕ → Ω) :
    signedResidual p h σ (-k) z - 2*signedResidual p h σ 0 z + signedResidual p h σ k z =
      p.shortWave h ψ k z - p.shortWave h φ k z -
        (E₀).indicator (fun z => (deltaC (signedInsertion p h) k z).re) z := by
  have hE : h.safe ((F.pinned r₀).grid.firstFace y) = (E₀) := rfl
  by_cases hs : z ∈ E₀ <;>
    simp only [signedResidual,Gauge.Shot.shortWave_eq,hE,hs,indicator,ite_true,ite_false,not_false_eq_true,
      signed_read,deltaC,Complex.add_re,Complex.sub_re,two_mul] <;> ring

end ShapeGauges
end Critical.Shield.Method.Vary
end