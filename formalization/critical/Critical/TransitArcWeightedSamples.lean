import Critical.TransitArcWeightedWave

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance arcWeightedSamplesSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

theorem weighted_waves {V : Op} (hv : PreservesThree V (direction i j))
    (hV : Symmetric V) (ht : 0 < t) (hu : t ≤ 1) (ha : ‖a‖ ≤ 1/8) (hs : s ∈ Icc (0:ℝ) 1)
    (hκ : 0 < κ) (hc : 0 ≤ C) (hA : 0 < A)
    (hm : ∀ l, MemLp (Z l) 2 μ) (hr : ∀ l, (∫ z, (Z l z)^2 ∂μ) ≤ A^2)
    (hw : ∀ᵐ z ∂μ, ∀ l, 1 ≤ Z l z)
    (hl : ∀ᵐ z ∂μ, CellDecay b (V*P z*V) κ (t*C) (fun l => Z l z))
    (hg : ∀ᵐ z ∂μ, CellDecay b (connector t a s*P z*V) κ (14000000*‖a‖*C) (fun l => Z l z)) :
    ∃ Y : Ω → ℝ, Integrable Y μ ∧ (∫ z, Y z ∂μ) ≤ C*shellFactor κ*(A+A) ∧
      ∀ᵐ z ∂μ, PinMeasured t a s i j (P z) (Y z) := by
  let k := direction i j
  let F := weightAt b Z (mode k)
  let G := weightAt b Z (mode (-k))
  have h₀ : 0 ≤ shellFactor κ := by
    have hh₀ := packing_nonneg κ
    have hh₁ := packing_nonneg (κ/2)
    have hh₂ := packing_nonneg (κ/2/2)
    unfold shellFactor
    positivity
  obtain ⟨hf,hf'⟩ := weight_mean hm hA hr _ ((torusOperatorMode_orthonormal 1).norm_eq_one k)
  obtain ⟨hh,hh'⟩ := weight_mean hm hA hr _ ((torusOperatorMode_orthonormal 1).norm_eq_one (-k))
  have hi : Integrable (fun z => C*shellFactor κ*(F z+G z)) μ :=
    (hf.add hh).const_mul _
  refine ⟨fun z => C*shellFactor κ*(F z+G z),hi,?_,?_⟩
  · rw [integral_const_mul,integral_add (show Integrable F μ from hf)
      (show Integrable G μ from hh)]
    exact mul_le_mul_of_nonneg_left (add_le_add hf' hh') (by positivity)
  filter_upwards [hw,hl,hg] with z hw' hl' hg'
  refine weighted_wave hv hV ht hu ha hs hκ hw' hc hl' hg' ?_
  intro l hx
  rcases hx with rfl|rfl
  · exact le_add_of_nonneg_right (Real.sqrt_nonneg _)
  exact le_add_of_nonneg_left (Real.sqrt_nonneg _)

end Critical.LinearFlow.Meter
