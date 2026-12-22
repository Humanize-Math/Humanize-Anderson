import Critical.TransitArcLegEigen

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance arcLegDifferenceSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

private theorem first_difference {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (x y : E) (c : ℂ) : c • (x-y) = x-c • y - (1-c) • x := by
  module

private theorem next_difference {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (x y z : E) (c : ℂ) :
    c • (x-y-(y-z)) = c • x-y-(y-c • z) + (2*(1-c)) • y := by
  module

theorem ThreeValues.first (h : ThreeValues V k t c) (U : Op) :
    (c:ℂ) • bracket (modShift k) U (mode (-k)) =
      bracket (modShift k) (U*V) (mode (-k)) - (1-(c:ℂ)) • (U*V) (mode 0) := by
  simp only [bracket,ContinuousLinearMap.sub_apply,ContinuousLinearMap.mul_apply,
    shift_apply,add_neg_cancel,h.zero,h.minus,map_smul]
  exact first_difference _ _ _

theorem ThreeValues.second (h : ThreeValues V k t c) (U : Op) :
    (c:ℂ) • double (modShift k) U (mode (-k)) =
      double (modShift k) (U*V) (mode (-k)) +
        (2*(1-(c:ℂ))) • modShift k ((U*V) (mode 0)) := by
  simp only [double,bracket,ContinuousLinearMap.sub_apply,ContinuousLinearMap.mul_apply,
    shift_apply,add_neg_cancel,add_zero,h.zero,h.minus,h.plus,map_smul,map_sub]
  exact next_difference _ _ _ _

theorem ThreeValues.recover (h : ThreeValues V k t c) {l : I}
    (hl : V (mode l) = (c:ℂ) • mode l)
    (hu : ‖(U*V) (mode l)‖ ≤ A) : ‖U (mode l)‖ ≤ 2*A := by
  have hc : 0 ≤ c := by linarith only [h.lower]
  rw [ContinuousLinearMap.mul_apply,hl,map_smul,norm_smul,Complex.norm_real,
    Real.norm_of_nonneg hc] at hu
  linarith only [hu,mul_le_mul_of_nonneg_right h.lower (norm_nonneg (U (mode l)))]

end Critical.LinearFlow.Meter
