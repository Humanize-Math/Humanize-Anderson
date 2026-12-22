import Critical.TransitArcLegSum

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance arcLegPairSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

variable [IsProbabilityMeasure μ] {Z : Fin b.n → Ω → ℝ}

open RealAxis


variable {ν : ProbabilityMeasure Ω}
local notation "μ₀" => (ν : Measure Ω)
variable {Y : Fin b.n → Fin b.n → Ω → ℝ} {a₀ : HeatSymbol}

open Shield.Alarm

def PairDecay (b : Seed.Cover (Real.sqrt t)) (M : Op) (κ A : ℝ)
    (V : Fin b.n → Fin b.n → ℝ) : Prop :=
  ∀ i j, ∀ {u v : E₀}, Inside u (b.center i) (Real.sqrt t) → Inside v (b.center j) (Real.sqrt t) →
    ‖⟪M u,v⟫_ℂ‖ ≤ (A*V i j)*Real.exp (-κ*(dist (b.center i) (b.center j)/Real.sqrt t))*‖u‖*‖v‖

theorem decayRow.le (hy : ∀ i j, Energy ν (Y i j) A) (κ : ℝ) (i : Fin b.n) (z : Ω) :
    1 ≤ decayRow b κ Y i z := by
  refine le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => ?_)
  exact mul_nonneg (Real.exp_pos _).le ((hy i j).nn z)

theorem PairDecay.row (hy : ∀ i j, Energy ν (Y i j) A)
    (hc : 0 ≤ C) (h : PairDecay b R (2*κ) C (fun i j => Y i j z)) :
    CellDecay b R κ C (fun i => decayRow b κ Y i z) := by
  intro i j u v hu hv
  let c := fun j => Real.exp (-κ*(dist (b.center i) (b.center j)/Real.sqrt t))
  have hs : c j * Y i j z ≤ decayRow b κ Y i z := by
    refine le_trans (Finset.single_le_sum (f:=fun l => c l*Y i l z) ?_ (Finset.mem_univ j))
      (le_add_of_nonneg_left zero_le_one)
    exact fun l _ => mul_nonneg (Real.exp_pos _).le ((hy i l).nn z)
  refine (h i j hu hv).trans ?_
  have he (r : ℝ) : Real.exp (-(2*κ)*r) = Real.exp (-κ*r)*Real.exp (-κ*r) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [he,show C*Y i j z*(c j*c j)=C*(c j*Y i j z)*c j by ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hc) (Real.exp_pos _).le)
    (norm_nonneg _)) (norm_nonneg _)

end Critical.LinearFlow.Meter
