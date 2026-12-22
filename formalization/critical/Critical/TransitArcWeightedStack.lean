import Critical.TransitArcPinDamp

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance arcWeightedStackSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

/-- Only three waves occur when a second difference is applied to the
negative input frequency. -/
def PreservesThree (V : Op) (k : I) : Prop :=
  V (mode 0) = mode 0 ∧ V (mode k) = mode k ∧ V (mode (-k)) = mode (-k)

theorem PreservesThree.pin {V : Op} (h : PreservesThree V k)
    (hp : Pinned (modShift k) (U*V) (mode (-k)) w A) :
    Pinned (modShift k) U (mode (-k)) w A := by
  obtain ⟨h₁,h₂,h₃⟩ := hp
  constructor
  · simpa only [ContinuousLinearMap.mul_apply,h.2.2] using h₁
  · simpa only [bracket,ContinuousLinearMap.mul_apply,ContinuousLinearMap.sub_apply,
      shift_apply,add_neg_cancel,h.1,h.2.2] using h₂
  simpa only [double,bracket,ContinuousLinearMap.mul_apply,ContinuousLinearMap.sub_apply,
    shift_apply,add_neg_cancel,add_zero,h.1,h.2.1,h.2.2] using h₃

theorem PreservesThree.near {V : Op} (h : PreservesThree V (direction i j))
    (hk : Switched i j k) : V (mode k) = mode k := by
  rcases hk with rfl|rfl
  · exact h.2.1
  exact h.2.2

theorem pin_damped_right {V : Op} (hv : PreservesThree V (direction i j))
    (ht : 0 < t) (hu : 0 ≤ A) (ha : ‖a‖ ≤ 1/8) (hs : s ∈ Icc (0:ℝ) 1)
    (hl : ∀ k, Switched i j k → |entry (mode k) (U*V)| ≤ t*A)
    (h : Pinned (modShift (direction i j)) (connector t a s*U*V)
      (mode (-direction i j)) (Real.sqrt t) (14000000*‖a‖*A))
    (hk : ∀ k, Switched i j k → ‖(connector t a s*U*V) (mode k)‖ ≤ 14000000*‖a‖*A) :
    PinMeasured t a s i j U A := by
  refine pin_damped ht hu ha hs ?_ (hv.pin h) ?_
  · intro l hh
    simpa only [entry,ContinuousLinearMap.mul_apply,hv.near hh] using hl _ hh
  intro l hh
  simpa only [ContinuousLinearMap.mul_apply,hv.near hh] using hk _ hh

end Critical.LinearFlow.Meter
