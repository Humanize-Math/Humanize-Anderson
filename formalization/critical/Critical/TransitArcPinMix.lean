import Critical.TransitArcPinVariances

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance arcPinMixSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

variable {ξ : ℝ}

/-- The same correction is used for both terms of the differentiated covariance. -/
structure PinMix (μ : Measure Ω) (d : Modes.Sample Ω) (t : ℝ) (a : Coordinates.Kinetic)
    (P : Ω → Op) (s N ξ σ : ℝ) where
  G : Ω → Op
  null : PinNull μ d t a s G
  drift : pinDrift μ d t a s G = 0
  spread : PinVariances μ d t a s (pinChange d t a P s G) (Real.sqrt (N^ξ/N)) σ
  waves : ∀ i j, ∃ D : Ω → ℝ, Integrable D μ ∧ (∫ z, D z ∂μ) ≤ N^ξ*σ ∧
    ∀ᵐ z ∂μ, PinMeasured t a s i j (pinChange d t a P s G z) (D z)

theorem PinMix.charges (h : PinMix μ d t a P s N ξ σ) (g : Safe d t a M)
    (hp : Mark P) (hs : s ∈ Icc (0:ℝ) 1) (hn : 1 ≤ N) (hξ : 0 < ξ) (hu : 0 ≤ σ) :
    |2*cov μ (energy d t a s 0) (ordinary d t (line a s) 0)| ≤ 2*(jetPrice*‖a‖*(N^ξ/N)) ∧
    |2*cov μ (markedEnergy d t a P s 0) (ordinary d t (line a s) 0) +
      2*cov μ (energy d t a s 0) (tangentEntry d t a P (line a s) 0)| ≤
        6*(jetPrice*‖a‖*(N^(2*ξ)*σ/N)) := by
  have hn' := zero_lt_one.trans_le hn
  rw [h.null.drift g hp hs h.drift]
  refine h.spread.charges hu (Real.sq_sqrt (by positivity)).le ?_
  rw [Real.sq_sqrt (by positivity),← mul_div_assoc,mul_comm σ]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le hn (by linarith only [hξ])) hu) hn'.le

theorem PinMix.tests (h : PinMix μ d t a P s N ξ σ) (g : Safe d t a M)
    (hp : Mark P) (hs : s ∈ Icc (0:ℝ) 1) (i j : Fin 4) :
    Nonempty (PinTests μ d t a P s i j (N^ξ*σ)) := by
  obtain ⟨D,hi,hh,hw⟩ := h.waves i j
  exact ⟨PinTests.corrected g hp hs h.null hi hh hw⟩

end Critical.LinearFlow.Meter
