import Critical.TransitArcPinDamp

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance arcPinTestsSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

def pinColumn (d : Modes.Sample Ω) (t : ℝ) (a : Coordinates.Kinetic)
    (s : ℝ) (Q : Ω → Op) (z : Ω) :=
  pinMixed t a s (reaction d t (line a s) z) (Q z)

def pinContrast (d : Modes.Sample Ω) (t : ℝ) (a : Coordinates.Kinetic)
    (s : ℝ) (Q : Ω → Op) (i j : Fin 4) (z : Ω) :=
  cosine (pinColumn d t a s Q z) i j

def pinEntry (t : ℝ) (a : Coordinates.Kinetic) (s : ℝ) (Q : Ω → Op) (k : I) (z : Ω) :=
  pinLow t (line a s) (Q z) k

/-- Only the two indicated expectations need be invariant under a change of tangent.
This allows an unbounded Gaussian correction. -/
structure PinTests (μ : Measure Ω) (d : Modes.Sample Ω) (t : ℝ) (a : Coordinates.Kinetic)
    (P : Ω → Op) (s : ℝ) (i j : Fin 4) (B : ℝ) where
  Q : Ω → Op
  D : Ω → ℝ
  integrable : Integrable D μ
  paid : (∫ z, D z ∂μ) ≤ B
  wave : ∀ᵐ z ∂μ, PinMeasured t a s i j (Q z) (D z)
  low : ∀ k, Switched i j k →
    (∫ z, pinEntry t a s Q k z ∂μ) = mean μ (tangentEntry d t a P (line a s)) k
  mixed : (∫ z, pinContrast d t a s Q i j z ∂μ) = cosine (mean μ (markedEnergy d t a P s)) i j

theorem PinTests.low_bound (h : PinTests μ d t a P s i j B) (ht : 0 < t)
    (hu : t ≤ 1) (ha : ‖a‖ ≤ 1/8) (hs : s ∈ Icc (0:ℝ) 1) (hk : Switched i j k) :
    t*|mean μ (tangentEntry d t a P (line a s)) k| ≤ 65536*B := by
  have hx (u : ℝ) : t*|u| = |t*u| := by rw [abs_mul,abs_of_pos ht]
  rw [← h.low k hk,hx,← integral_const_mul,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (h.integrable.const_mul 65536) ?_).trans ?_
  swap
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left h.paid (by norm_num)
  filter_upwards [h.wave] with z hz
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos ht]
  exact hz.low ht hu (line_norm ha hs) hk

theorem PinTests.mixed_bound (h : PinTests μ d t a P s i j B) (hs : s ∈ Icc (0:ℝ) 1)
    (g : Safe d t a M) (hu : t ≤ 1) (hc : 0 ≤ C)
    (hr : ∀ z, SmoothAt (modShift (direction i j)) (reaction d t (line a s) z)
      (Real.sqrt t) (C*t)) :
    |cosine (mean μ (markedEnergy d t a P s)) i j| ≤ 2*(‖a‖*pinPrice C*B) := by
  rw [← h.mixed,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (h.integrable.const_mul (2*(‖a‖*pinPrice C))) ?_).trans ?_
  swap
  · rw [integral_const_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h.paid
      (by unfold pinPrice; positivity)) zero_le_two
  filter_upwards [h.wave] with z hz
  rw [Real.norm_eq_abs,mul_assoc]
  exact hz.mixed g.origin.positive hu g.origin.small hs ((g _ hs).symmetric _) (hr z)

end Critical.LinearFlow.Meter
