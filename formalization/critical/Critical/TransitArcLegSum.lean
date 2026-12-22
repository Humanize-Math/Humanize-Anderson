import Critical.TransitArcWeightedThermal
import Critical.ModulationVector

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance arcLegSumSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

theorem energy_sum {ι : Type} (S : Finset ι) {X : ι → Ω → ℝ} {U : ι → ℝ}
    (h : ∀ i, Energy ν (X i) (U i)) :
    Energy ν (fun z => ∑ i ∈ S, X i z) (∑ i ∈ S, U i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine ⟨le_rfl,fun _ => le_rfl,measurable_const,integrable_const _,?_⟩
    simp
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

def decayRow (b : Seed.Cover (Real.sqrt t)) (κ : ℝ)
    (Y : Fin b.n → Fin b.n → Ω → ℝ) (i : Fin b.n) (z : Ω) :=
  1 + ∑ j, Real.exp (-κ*(dist (b.center i) (b.center j)/Real.sqrt t))*Y i j z

theorem decayRow.energy (ht : 0 < t) (hu : t ≤ 1) (hk : 0 < κ) (ha : 0 ≤ A)
    (hy : ∀ i j, Energy ν (Y i j) A) (i : Fin b.n) :
    Energy ν (decayRow b κ Y i) (1+packing κ*A) := by
  have hc : Energy ν (fun _ => 1) 1 :=
    ⟨zero_le_one,fun _ => zero_le_one,measurable_const,integrable_const _,by simp⟩
  let c := fun j => Real.exp (-κ*(dist (b.center i) (b.center j)/Real.sqrt t))
  have hs : Energy ν (decayRow b κ Y i) (1+∑ j, c j*A) :=
    hc.add (energy_sum Finset.univ (fun j => (hy i j).scale (C:=c j) (Real.exp_pos _).le))
  have he : 1 + ∑ j, c j*A ≤ 1+packing κ*A := by
    rw [← Finset.sum_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (decay_sum b (Real.sqrt_pos.mpr ht) (Real.sqrt_le_one.mpr hu) hk _) ha)
  exact ⟨hs.pos.trans he,hs.nn,hs.meas,hs.int,hs.bound.trans (pow_le_pow_left₀ hs.pos he 2)⟩

end Critical.LinearFlow.Meter
