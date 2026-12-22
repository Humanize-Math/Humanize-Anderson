import Critical.TransitArcLegPair

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance arcLegThermalSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

structure ThermalPairs (ν : ProbabilityMeasure Ω) (a₀ : HeatSymbol) (b : Seed.Cover (Real.sqrt t))
    (a : Coordinates.Kinetic) (s κ C A : ℝ) (P : Ω → Op) where
  Y : Fin b.n → Fin b.n → Ω → ℝ
  price : ∀ i j, Energy ν (Y i j) A
  outer : ∀ᵐ z ∂(ν : Measure Ω), ∀ τ, SmallHeat (t/512) τ → ∀ u, SmallHeat (t/512) u →
    PairDecay b (heat a₀ τ*P z*heat a₀ u) (2*κ) (t*C) (fun i j => Y i j z)
  inner : ∀ᵐ z ∂(ν : Measure Ω), ∀ u, SmallHeat (t/512) u →
    PairDecay b (connector t a s*P z*heat a₀ u) (2*κ) (14000000*‖a‖*C) (fun i j => Y i j z)

def ThermalPairs.cells (h : ThermalPairs ν a₀ b a s κ C A P)
    (ht : 0 < t) (hu : t ≤ 1) (hk : 0 < κ) (hc : 0 ≤ C) (ha : 0 ≤ A) :
    ThermalCells μ₀ a₀ b a s κ C (1+packing κ*A) P := by
  have he := decayRow.energy ht hu hk ha h.price
  refine ⟨decayRow b κ h.Y,?_,fun i => (he i).bound,
    .of_forall fun z i => decayRow.le h.price κ i z,?_,?_⟩
  · intro i
    exact (memLp_two_iff_integrable_sq (he i).meas.aestronglyMeasurable).mpr (he i).int
  · filter_upwards [h.outer] with z hz
    exact fun τ hτ u hu' => PairDecay.row h.price (by positivity) (hz τ hτ u hu')
  · filter_upwards [h.inner] with z hz
    exact fun u hu' => PairDecay.row h.price (by positivity) (hz u hu')

end Critical.LinearFlow.Meter
