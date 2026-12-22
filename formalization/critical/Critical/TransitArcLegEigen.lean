import Critical.TransitArcLegColumns
import Critical.TransitArcWeightedSamples

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance arcLegEigenSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

structure ThreeValues (V : Op) (k : I) (t c : ℝ) : Prop where
  lower : 1/2 ≤ c
  upper : c ≤ 1
  loss : 1-c ≤ t
  zero : V (mode 0) = mode 0
  plus : V (mode k) = (c:ℂ) • mode k
  minus : V (mode (-k)) = (c:ℂ) • mode (-k)

theorem flat_mode (ht : 0 < t) (k : I) :
    stripHeat flatLeg t (mode k) = (Real.exp (-(t/512*frequency k)):ℂ) • mode k := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext l
  rw [strip_repr flatLeg ht,flat_rate,map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
  by_cases he : l = k
  · rw [he]
  rw [HilbertBasis.repr_apply_apply,torusOperatorFourierBasis_apply,
    (torusOperatorMode_orthonormal 1).inner_eq_zero he,mul_zero,mul_zero]

theorem flat_three (ht : 0 < t) (hu : t ≤ 1) (hk : frequency k ≤ 128) :
    ThreeValues (stripHeat flatLeg t) k t (Real.exp (-(t/512*frequency k))) := by
  have hh : 0 ≤ frequency k := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hx := Real.add_one_le_exp (-(t/512*frequency k))
  have hd := mul_le_mul_of_nonneg_left hk ht.le
  refine ⟨by linarith only [hd,hu,hx],
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)),
    by linarith only [hd,ht,hx],strip_zero flatLeg ht,flat_mode ht k,?_⟩
  have he : frequency (-k) = frequency k := by
    simp only [frequency,gridPoint,Pi.neg_apply,Int.cast_neg,mul_neg,neg_sq]
  rw [flat_mode ht,he]

theorem ThreeValues.near (h : ThreeValues V (direction i j) t c) (hk : Switched i j k) :
    V (mode k) = (c:ℂ) • mode k := by
  rcases hk with rfl|rfl
  · exact h.plus
  exact h.minus

theorem ThreeValues.entry (h : ThreeValues V (direction i j) t c)
    (hs : Symmetric V) (hk : Switched i j k)
    (hb : |Meter.entry (mode k) (V*U*V)| ≤ A) : |Meter.entry (mode k) U| ≤ 4*A := by
  have hc : 0 ≤ c := by linarith only [h.lower]
  rw [Meter.entry,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,← hs,
    h.near hk,map_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal,
    Complex.re_ofReal_mul,Complex.re_ofReal_mul,abs_mul,abs_mul,abs_of_nonneg hc] at hb
  have h₀ : 1/4 ≤ c*c := by nlinarith only [h.lower]
  rw [Meter.entry]
  linarith only [hb,mul_le_mul_of_nonneg_right h₀ (abs_nonneg (⟪mode k,U (mode k)⟫_ℂ).re)]

end Critical.LinearFlow.Meter
