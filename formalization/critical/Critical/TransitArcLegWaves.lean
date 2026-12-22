import Critical.TransitArcLegWave
import Critical.TransitArcLegJoint

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance arcLegWavesSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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


variable {ν : ProbabilityMeasure Ω}
local notation "μ₀" => (ν : Measure Ω)

theorem flat_waves (ht : 0 < t) (hu : t ≤ 1) (ha : ‖a‖ ≤ 1/8) (hs : s ∈ Icc (0:ℝ) 1)
    (hκ : 0 < κ) (hc : 0 ≤ C) (hσ : 0 ≤ σ) (hA : 0 < A)
    (hv : SmoothAt (modShift (direction i j)) (stripHeat flatLeg t) (Real.sqrt t) C)
    (he : ∀ l, Energy ν (Z l) A) (hw : ∀ z l, 1 ≤ Z l z)
    (hl : ∀ᵐ z ∂μ₀, CellDecay b (stripHeat flatLeg t*P z*stripHeat flatLeg t) κ (t*σ)
      (fun l => Z l z))
    (hg : ∀ᵐ z ∂μ₀, CellDecay b (flatMixed t a s (P z)) κ (‖a‖*σ/t) (fun l => Z l z)) :
    ∃ Y : Ω → ℝ, Integrable Y μ₀ ∧ (∫ z, Y z ∂μ₀) ≤ (4+40*C)*(σ*shellFactor κ*(A+A)) ∧
      ∀ᵐ z ∂μ₀, PinMeasured t a s i j (P z) (Y z) := by
  have hm (l) : MemLp (Z l) 2 μ₀ :=
    (memLp_two_iff_integrable_sq (he l).meas.aestronglyMeasurable).mpr (he l).int
  have hr := fun l => (he l).bound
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
  have hi : Integrable (fun z => (4+40*C)*(σ*shellFactor κ*(F z+G z))) μ₀ :=
    ((hf.add hh).const_mul _).const_mul _
  refine ⟨_,hi,?_,?_⟩
  · rw [integral_const_mul,integral_const_mul,integral_add (show Integrable F μ₀ from hf)
      (show Integrable G μ₀ from hh)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (add_le_add hf' hh') (by positivity)) (by positivity)
  filter_upwards [hl,hg] with z hl' hg'
  refine flat_wave ht hu ha hs hκ (hw z) hc hσ hv hl' hg' ?_
  intro l hx
  rcases hx with rfl|rfl
  · exact le_add_of_nonneg_right (Real.sqrt_nonneg _)
  exact le_add_of_nonneg_left (Real.sqrt_nonneg _)

end Critical.LinearFlow.Meter
