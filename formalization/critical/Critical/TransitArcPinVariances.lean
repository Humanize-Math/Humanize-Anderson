import Critical.TransitArcPinSpread

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance arcPinVarSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local notation "I" => Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M : ℝ}


open Trajectory.FirstContact.Outer.Modulation Trajectory.Body
variable {L : Coordinates.Kinetic} {k : I}

open TwoLoop.Return.Difference
variable {i j : Fin 4} {R T U : Op} {w C A B p q : ℝ} {e : E₀}

local notation "modShift" => Trajectory.FirstContact.Outer.Modulation.shift
local notation "mode" => torusOperatorMode 1

variable {μ : Measure Ω} {κ δ : ℝ}
open Trajectory.FirstContact.Outer.Residual


variable {P : Ω → Op} {H N : ℝ} {D : Ω → ℝ}

open Shield.Alarm.Mass ProbabilityTheory
variable [IsProbabilityMeasure μ] {G : Ω → Op} {X Y : Ω → ℝ}
  {σ ρ : ℝ}

structure PinVariances (μ : Measure Ω) (d : Modes.Sample Ω) (t : ℝ)
    (a : Coordinates.Kinetic) (s : ℝ) (Q : Ω → Op) (ρ σ : ℝ) : Prop where
  plain : SpreadAt μ (ordinary d t (line a s) 0) ρ
  balance : ∃ η : ℝ, 1 ≤ η ∧
    SpreadAt μ (energy d t a s 0) (‖a‖*(ρ/η)) ∧
    SpreadAt μ (pinEntry t a s Q 0) (σ*(η*ρ))
  cross : SpreadAt μ (fun z => pinColumn d t a s Q z 0) (‖a‖*(σ*ρ))

theorem PinVariances.charges (h : PinVariances μ d t a s G ρ σ)
    (hs : 0 ≤ σ) (ha : ρ^2 ≤ A) (hb : σ*ρ^2 ≤ B) :
    |2*cov μ (energy d t a s 0) (ordinary d t (line a s) 0)| ≤ 2*(jetPrice*‖a‖*A) ∧
    |2*pinDrift μ d t a s G| ≤ 6*(jetPrice*‖a‖*B) := by
  obtain ⟨η,hη,hq,hm⟩ := h.balance
  have hp := zero_lt_one.trans_le hη
  have hr := h.plain.positive
  have h₁ := (hq.covariance h.plain).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (div_le_self hr hη) (norm_nonneg _)) hr)
  have h₂ := h.plain.covariance h.cross
  have h₃ : |cov μ (energy d t a s 0) (pinEntry t a s G 0)| ≤ ‖a‖*(σ*ρ^2) := by
    refine (hq.covariance hm).trans_eq ?_
    field_simp
    ring
  have he (X : ℝ) (hx : 0 ≤ X) : ‖a‖*X ≤ jetPrice*‖a‖*X := by
    rw [mul_assoc]
    exact le_mul_of_one_le_left (by positivity) one_le_jetPrice
  constructor
  · rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    refine mul_le_mul_of_nonneg_left (h₁.trans ?_) zero_le_two
    rw [mul_assoc ‖a‖,← sq]
    exact (mul_le_mul_of_nonneg_left ha (norm_nonneg _)).trans (he _ ((sq_nonneg _).trans ha))
  have h₄ := (mul_le_mul_of_nonneg_left hb (norm_nonneg a)).trans
    (he _ ((mul_nonneg hs (sq_nonneg _)).trans hb))
  rw [pinDrift,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  refine (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
    (add_le_add h₂ h₃)) zero_le_two).trans ?_
  linarith only [h₄,mul_nonneg (norm_nonneg a) (mul_nonneg hs (sq_nonneg ρ))]

end Critical.LinearFlow.Meter
