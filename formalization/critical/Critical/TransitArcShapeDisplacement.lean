import Critical.TransitArcShapeValue

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance arcShapeDisplacementSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local notation "I" => Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M : ℝ}


open Trajectory.FirstContact.Outer.Modulation Trajectory.Body
variable {L : Coordinates.Kinetic} {k : I}

open TwoLoop.Return.Difference
variable {i j : Fin 4} {R T U : Op} {w C A B p q : ℝ} {e : E₀}

local notation "modShift" => Trajectory.FirstContact.Outer.Modulation.shift
local notation "mode" => torusOperatorMode 1

def shapeOp (p : ℝ) (R : Op) := (p:ℂ) • R - 1

theorem shape_op_symm (h : Symmetric R) (p : ℝ) : Symmetric (shapeOp p R) := by
  intro f g
  simp only [shapeOp,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply,inner_sub_left,inner_sub_right,inner_smul_left,
    inner_smul_right,Complex.conj_ofReal,h f g]

private theorem shape_bracket (T R : Op) (p : ℝ) :
    bracket T ((p:ℂ) • R) = (p:ℂ) • bracket T R := by
  rw [bracket,bracket,smul_mul_assoc,mul_smul_comm,smul_sub]

theorem shape_displacement_smooth (h : SmoothAt T R w (C*t)) (hw : 0 ≤ w)
    (hc : 0 ≤ C) (hp : 0 < p) (hu : t*p ≤ 2) :
    SmoothAt T (shapeOp p R) w (2*C+1) := by
  have hh : p*(C*t) ≤ 2*C := by linarith only [mul_le_mul_of_nonneg_right hu hc]
  have he : bracket T (shapeOp p R) = (p:ℂ) • bracket T R := by
    rw [shapeOp,bracket_sub,bracket_one,sub_zero,shape_bracket]
  have h₀ : ‖(p:ℂ)‖ = p := by rw [Complex.norm_real,Real.norm_of_nonneg hp.le]
  have hb (V : Op) : ‖(p:ℂ) • V‖ ≤ p*‖V‖ := (norm_smul_le (p:ℂ) V).trans_eq (by rw [h₀])
  constructor
  · refine (norm_sub_le _ _).trans ?_
    exact add_le_add ((hb R).trans ((mul_le_mul_of_nonneg_left h.zero hp.le).trans hh))
      ContinuousLinearMap.norm_id_le
  · rw [he]
    refine (hb _).trans ?_
    refine (mul_le_mul_of_nonneg_left h.one hp.le).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hh.trans (le_add_of_nonneg_right zero_le_one)) hw
  rw [double,he,shape_bracket]
  refine (hb _).trans ?_
  refine (mul_le_mul_of_nonneg_left h.two hp.le).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hh.trans (le_add_of_nonneg_right zero_le_one)) (sq_nonneg _)

theorem shape_quadratic_entry (h : Symmetric R) (p : ℝ) (e : E₀) (T : Op) :
    quadratic T (displacement e p R) (displacement e p R) =
      entry e (shapeOp p R * T * shapeOp p R) := by
  rw [entry,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,← shape_op_symm h p _ _]
  rfl

end Critical.LinearFlow.Meter
