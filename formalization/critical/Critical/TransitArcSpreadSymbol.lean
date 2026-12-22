import Critical.TransitArcWeightedHeat
import Critical.FastMetricJet

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance arcSpreadSymbolSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

open Seed Shield.Alarm.Mass
variable {b : Seed.Cover (Real.sqrt t)} {W : Fin b.n → ℝ}

variable {α β γ v₀ : ℝ}


open RealAxis
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)
variable (a₀ : HeatSymbol)

def stripRate (t : ℝ) (k : I) := t/512*(a₀.ω k - a₀.ω 0)

def stripSymbol (t : ℝ) (a L : Coordinates.Kinetic) (k : I) :=
  slopeAt t a L k * Real.exp (2*stripRate a₀ t k)

def stripJet (t : ℝ) (a L : Coordinates.Kinetic) := harmonics (stripSymbol a₀ t a L)

theorem strip_rate_bound (ht : 0 < t) (k : I) :
    2*stripRate a₀ t k ≤ t/8*massiveFrequency 1 k := by
  have hp := massiveFrequency_pos zero_lt_one k
  have hz : 0 ≤ a₀.ω 0 := by
    linarith only [a₀.lower 0,massiveFrequency_pos zero_lt_one (0:I)]
  have he : a₀.ω k ≤ massiveFrequency 1 k*2 := by
    linarith only [a₀.upper k,show massiveFrequency 1 k = 1+frequency k from rfl]
  unfold stripRate
  linarith only [mul_le_mul_of_nonneg_left he ht.le,mul_nonneg ht.le hz,mul_pos ht hp]

theorem strip_bound (ht : 0 < t) (ha : ‖a‖ ≤ 1/8) (L : Coordinates.Kinetic) (k : I) :
    |stripSymbol a₀ t a L k| ≤
      8*‖L‖*(16/t) * freeHeatSymbol (t/8) (massiveFrequency 1 k) := by
  rw [stripSymbol,abs_mul,abs_of_pos (Real.exp_pos _)]
  refine (mul_le_mul_of_nonneg_right (slopeAt_bound ht ha L k) (Real.exp_pos _).le).trans ?_
  unfold cap freeHeatSymbol
  rw [← mul_assoc,mul_assoc _ (Real.exp _),← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.exp_le_exp]
  linarith only [strip_rate_bound a₀ ht k]

theorem strip_sum (ht : 0 < t) (ha : ‖a‖ ≤ 1/8) (L : Coordinates.Kinetic) :
    Summable (stripSymbol a₀ t a L) :=
  Summable.of_norm_bounded _ ((Shield.Alarm.Mass.heat_sum
    (by positivity : 0 < t/8) 1).mul_left (8*‖L‖*(16/t))) fun k =>
      (Real.norm_eq_abs _).trans_le (strip_bound a₀ ht ha L k)

end Critical.LinearFlow.Meter
