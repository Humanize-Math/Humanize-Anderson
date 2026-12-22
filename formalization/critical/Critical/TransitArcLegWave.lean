import Critical.TransitArcLegMeasured
import Critical.TransitArcWeightedSamples

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance arcLegWaveSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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


variable {V S : Op} {c : ℝ}


variable {σ : ℝ}

theorem flat_wave (ht : 0 < t) (hu : t ≤ 1) (ha : ‖a‖ ≤ 1/8) (hs : s ∈ Icc (0:ℝ) 1)
    (hκ : 0 < κ) (hw : ∀ l, 1 ≤ W l) (hc : 0 ≤ C) (hσ : 0 ≤ σ)
    (hv : SmoothAt (modShift (direction i j)) (stripHeat flatLeg t) (Real.sqrt t) C)
    (hl : CellDecay b (stripHeat flatLeg t*U*stripHeat flatLeg t) κ (t*σ) W)
    (hg : CellDecay b (flatMixed t a s U) κ (‖a‖*σ/t) W)
    (hd : ∀ k, Switched i j k → weightedNorm b W (mode k) ≤ A) :
    PinMeasured t a s i j U ((4+40*C)*(σ*shellFactor κ*A)) := by
  have hw' := Real.sqrt_pos.mpr ht
  have hu' := Real.sqrt_le_one.mpr hu
  have he : 0 ≤ A := ((norm_nonneg _).trans (weighted_dominate hw _)).trans (hd _ (Or.inl rfl))
  have h₀ : 0 ≤ shellFactor κ := by
    have hh₀ := packing_nonneg κ
    have hh₁ := packing_nonneg (κ/2)
    have hh₂ := packing_nonneg (κ/2/2)
    unfold shellFactor
    positivity
  refine flat_measured ht hu ha hs hc (by positivity) hv ?_ ?_
  · intro l hh
    have hp := hl.pin (direction i j) (by positivity) hw hw' hu' hκ (direction_bound i j)
      (mode l) (hd l hh)
    exact hp.zero.trans_eq (by ring)
  intro l hh
  have hp := hg.pin (direction i j) (by positivity) hw hw' hu' hκ (direction_bound i j)
    (mode l) (hd l hh)
  exact hp.increase hw'.le (le_of_eq (by ring))

end Critical.LinearFlow.Meter
