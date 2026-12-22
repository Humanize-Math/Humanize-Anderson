import Critical.TransitArcLegPin

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance arcLegDampSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

theorem Pinned.unscale (hp : 0 < p) (h : Pinned S ((p:ℂ) • U) e w A) :
    Pinned S U e w (A/p) := by
  have he (M : Op) : bracket S ((p:ℂ) • M) = (p:ℂ) • bracket S M := by
    rw [bracket,bracket,smul_mul_assoc,mul_smul_comm,smul_sub]
  obtain ⟨h₀,h₁,h₂⟩ := h
  simp only [double,he,ContinuousLinearMap.smul_apply,norm_smul,Complex.norm_real,
    Real.norm_of_nonneg hp.le] at h₀ h₁ h₂
  constructor
  · exact (le_div_iff₀' hp).mpr h₀
  · rw [← mul_div_assoc]
    exact (le_div_iff₀' hp).mpr h₁
  rw [← mul_div_assoc]
  exact (le_div_iff₀' hp).mpr h₂

def flatMixed (t : ℝ) (a : Coordinates.Kinetic) (s : ℝ) (U : Op) :=
  stripJet flatLeg t (line a s) (-a)*stripHeat flatLeg t*
    ((refSum t (line a s) 0:ℂ) • U)*stripHeat flatLeg t

theorem flat_product (ht : 0 < t) (ha : ‖a‖ ≤ 1/8) (hs : s ∈ Icc (0:ℝ) 1) (U : Op) :
    stripHeat flatLeg t*flatMixed t a s U =
      (refSum t (line a s) 0:ℂ) • (connector t a s*U*stripHeat flatLeg t) := by
  rw [flatMixed,← mul_assoc,← mul_assoc,← mul_assoc,(strip_connector flatLeg ht ha hs).pull,
    mul_smul_comm,smul_mul_assoc]

theorem flat_normal (ht : 0 < t) (ha : ‖a‖ ≤ 1/8) (hs : s ∈ Icc (0:ℝ) 1)
    (hu : 0 ≤ A) : A/refSum t (line a s) 0 ≤ t*A := by
  rw [div_eq_mul_inv,mul_comm]
  exact mul_le_mul_of_nonneg_right (normal_green ht ha hs 0).2 hu

theorem flat_undamp (ht : 0 < t) (ha : ‖a‖ ≤ 1/8) (hs : s ∈ Icc (0:ℝ) 1)
    (h : Pinned (modShift k) (flatMixed t a s U) e (Real.sqrt t) A)
    (hv : SmoothAt (modShift k) (stripHeat flatLeg t) (Real.sqrt t) C) :
    Pinned (modShift k) (connector t a s*U*stripHeat flatLeg t) e (Real.sqrt t)
      (t*(4*(C*A))) := by
  have hd := h.left hv (Real.sqrt_nonneg t)
  rw [flat_product ht ha hs] at hd
  exact (hd.unscale (refSum_pos ht (line_norm ha hs) 0)).increase (Real.sqrt_nonneg t)
    (flat_normal ht ha hs ((norm_nonneg _).trans hd.zero))

end Critical.LinearFlow.Meter
