import PaperAlignment.ShapeChordUnitCost

/-! Initial mass forcing due to the signed profile. Its scalar budget
is exponentially smaller than the allowed mass-parameter interval. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance chordUnitMassOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
open Gauge.Shot (chordCost allowance)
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

theorem unit_mass {C R σ t : ℝ} (f : p.ShapeFlight h φ ψ C R σ t)
    (d : p.ChordZone h σ) (hs : (c₀).S ≤ 1) :
    |massRow p h hw σ (1,0,0,0)| ≤ 4/β^2 * (allowance β A)^2 := by
  let X := allowance β A
  have hx : 0 ≤ X := (Real.exp_pos _).le
  have hb : 0 ≤ 4/β^2 := by positivity
  have h₀ : directionAt σ w.2.1.2.1 (1,0,0,0) = 0 := by
    simp [directionAt]
  have hi := f.budget 0 1
  rw [show chordCost (c₀).S h.data.g 0 1 = 1 by simp [chordCost],mul_one] at hi
  have hm := (hi.scale hx).scale hb
  rw [massRow_eq,spectrum,LinearMap.pi_apply,p.factorAt_zero,one_smul]
  change |(c₀).S * (∫ z in (E₀), obs 0 (physicalMap p h σ z (1,0,0,0)) ∂ν₀)| ≤ _
  rw [← integral_const_mul]
  refine row_major (hm.mono (by unfold X; rw [sq (allowance β A)]) (.of_forall fun z => ?_))
  let D := h.shapeJet φ ψ 0 1 z
  have he : physicalMap p h σ z (1,0,0,0) =
      Gauge.Shot.sandwich (c₀) z 0 (h.velocity 0 z D (k₀)) := by
    change jointResponse p h σ z (1,0,0,0) = _
    dsimp only [jointResponse]
    rw [h₀]
    rfl
  have hd : ‖h.velocity 0 z D (k₀)‖ ≤ X * ‖D‖ := by
    have hh := h.chord_speed (j:=k₀) p.bound 0 z D
    simp only [Prod.fst_zero,Prod.snd_zero,norm_zero,zero_mul,max_eq_right (norm_nonneg _)] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right d.speed (norm_nonneg _))
  rw [he]
  refine (unit_insert p h hs z _).trans (mul_le_mul_of_nonneg_left ?_ hb)
  rw [mul_left_comm X]
  exact mul_le_mul_of_nonneg_left hd (c₀).positive.le

end ShapeGauges
end Critical.Shield.Method.Vary
end