import Critical.TransitArcWeightedMean
import Critical.TransitArcWeightedPin
import Critical.TransitArcWeightedStack

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance arcWeightedWaveSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

theorem Pinned.increase {S : Op} (h : Pinned S R e w A)
    (hw : 0 ≤ w) (hb : A ≤ B) : Pinned S R e w B :=
  ⟨h.zero.trans hb,h.one.trans (mul_le_mul_of_nonneg_left hb hw),
    h.two.trans (mul_le_mul_of_nonneg_left hb (sq_nonneg _))⟩

theorem weighted_wave {V : Op} (hv : PreservesThree V (direction i j))
    (hV : Symmetric V) (ht : 0 < t) (hu : t ≤ 1) (ha : ‖a‖ ≤ 1/8) (hs : s ∈ Icc (0:ℝ) 1)
    (hκ : 0 < κ) (hw : ∀ l, 1 ≤ W l) (hc : 0 ≤ C)
    (hl : CellDecay b (V*U*V) κ (t*C) W)
    (hg : CellDecay b (connector t a s*U*V) κ (14000000*‖a‖*C) W)
    (hd : ∀ k, Switched i j k → weightedNorm b W (mode k) ≤ A) :
    PinMeasured t a s i j U (C*shellFactor κ*A) := by
  have hw' := Real.sqrt_pos.mpr ht
  have hu' := Real.sqrt_le_one.mpr hu
  have hh (k : I) (hk : Switched i j k) :=
    hg.pin (direction i j) (by positivity) hw hw' hu' hκ (direction_bound i j)
      (mode k) (hd k hk)
  have he : 0 ≤ A := ((norm_nonneg _).trans (weighted_dominate hw _)).trans (hd _ (Or.inl rfl))
  have h₀ : 0 ≤ shellFactor κ := by
    have hh₀ := packing_nonneg κ
    have hh₁ := packing_nonneg (κ/2)
    have hh₂ := packing_nonneg (κ/2/2)
    unfold shellFactor
    positivity
  have h₁ : 14000000*‖a‖*C*shellFactor κ*A ≤
      14000000*‖a‖*(C*shellFactor κ*A) := by apply le_of_eq;ring
  refine pin_damped_right hv ht (by positivity) ha hs ?_
    ((hh _ (Or.inr rfl)).increase hw'.le h₁) (fun k hk => (hh _ hk).zero.trans h₁)
  intro k hk
  have hp := hl.pin (direction i j) (by positivity) hw hw' hu' hκ (direction_bound i j)
    (mode k) (hd k hk)
  have he' : entry (mode k) (U*V) = entry (mode k) (V*U*V) := by
    rw [entry,entry,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
      ContinuousLinearMap.mul_apply,← hV,hv.near hk]
  rw [he']
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  rw [(torusOperatorMode_orthonormal 1).norm_eq_one,one_mul]
  exact hp.zero.trans_eq (by ring)

end Critical.LinearFlow.Meter
