import Critical.TransitArcLegSmooth
import Critical.TransitArcLegDamp

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance arcLegMeasuredSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

theorem flat_measured (ht : 0 < t) (hu : t ≤ 1) (ha : ‖a‖ ≤ 1/8) (hs : s ∈ Icc (0:ℝ) 1)
    (hc : 0 ≤ C) (hb : 0 ≤ B)
    (hv : SmoothAt (modShift (direction i j)) (stripHeat flatLeg t) (Real.sqrt t) C)
    (hl : ∀ k, Switched i j k →
      ‖(stripHeat flatLeg t*U*stripHeat flatLeg t) (mode k)‖ ≤ t*B)
    (hm : ∀ k, Switched i j k →
      Pinned (modShift (direction i j)) (flatMixed t a s U) (mode k) (Real.sqrt t) (‖a‖*B/t)) :
    PinMeasured t a s i j U ((4+40*C)*B) := by
  have he := flat_three (k:=direction i j) ht hu (direction_bound i j)
  have hg (l) (hh : Switched i j l) := flat_undamp ht ha hs (hm l hh) hv
  have hd : 10*(t*(4*(C*(‖a‖*B/t)))) ≤ 14000000*‖a‖*((4+40*C)*B) := by
    rw [show t*(4*(C*(‖a‖*B/t))) = 4*(C*(‖a‖*B)) by field_simp]
    linarith only [mul_nonneg (norm_nonneg a) hb,mul_nonneg hc (mul_nonneg (norm_nonneg a) hb)]
  refine pin_damped ht (by positivity) ha hs ?_
    ((he.pin ht hu (hg _ (Or.inr rfl))).increase (Real.sqrt_nonneg _) hd) ?_
  · intro l hh
    have hj : |entry (mode l) (stripHeat flatLeg t*U*stripHeat flatLeg t)| ≤ t*B := by
      refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
      rw [(torusOperatorMode_orthonormal 1).norm_eq_one,one_mul]
      exact hl l hh
    refine (he.entry (strip_symmetric flatLeg t) hh hj).trans ?_
    linarith only [mul_nonneg hc (mul_nonneg ht.le hb)]
  intro l hh
  refine (he.recover (he.near hh) (hg l hh).zero).trans (le_trans ?_ hd)
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

end Critical.LinearFlow.Meter
