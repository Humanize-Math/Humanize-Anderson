import Critical.TransitArcShapeMean
import Critical.FastColumnMixed

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance arcPinCrossSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local notation "I" => Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M : ℝ}


open Trajectory.FirstContact.Outer.Modulation Trajectory.Body
variable {L : Coordinates.Kinetic} {k : I}

open TwoLoop.Return.Difference
variable {i j : Fin 4} {R T U : Op} {w C A B p q : ℝ} {e : E₀}

local notation "modShift" => Trajectory.FirstContact.Outer.Modulation.shift
local notation "mode" => torusOperatorMode 1

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {κ δ : ℝ}
open Trajectory.FirstContact.Outer.Residual


theorem pin_cross (hR : Symmetric R) (T U : Op) (e : E₀) (p : ℝ) :
    quadratic T (displacement e p R) (marked e p U) =
      p*entry e (shapeOp p R*T*U) := by
  change (⟪shapeOp p R e,T ((p:ℂ) • U e)⟫_ℂ).re = _
  rw [shape_op_symm hR p,map_smul,map_smul,inner_smul_right,Complex.re_ofReal_mul]
  rfl

theorem pin_scale {v : I → ℝ} (p : ℝ) (i j : Fin 4) :
    cosine (fun k => p*v k) i j = p*cosine v i j := by
  unfold cosine
  ring

theorem pin_diff {f g u v : E₀} (T : Op) (hg : ‖g‖ ≤ A) (hu : ‖u‖ ≤ B)
    (hf : ‖f-g‖ ≤ p) (hv : ‖u-v‖ ≤ q) :
    |quadratic T f u - quadratic T g v| ≤ (p*B+A*q)*‖T‖ := by
  have ha := (norm_nonneg _).trans hg
  have hb := (norm_nonneg _).trans hu
  have hp := (norm_nonneg _).trans hf
  have hq := (norm_nonneg _).trans hv
  have he : quadratic T f u - quadratic T g v =
      quadratic T (f-g) u + quadratic T g (u-v) := by
    simp only [quadratic,map_sub,inner_sub_left,inner_sub_right,Complex.sub_re]
    ring
  rw [he]
  refine (abs_add_le _ _).trans ((add_le_add (shape_quadratic _ _ _)
    (shape_quadratic _ _ _)).trans ?_)
  refine le_trans (b:=p*(‖T‖*B)+A*(‖T‖*q)) ?_ (le_of_eq (by ring))
  gcongr

theorem pin_mark (h : ‖U e‖ ≤ t*B) (ht : 0 < t) (hp : 0 < p) (he : t*p ≤ 256) :
    ‖marked e p U‖ ≤ 256*B := by
  have hb := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans h) ht
  rw [marked,norm_smul,Complex.norm_real,Real.norm_of_nonneg hp.le]
  exact (mul_le_mul_of_nonneg_left h hp.le).trans (by
    linarith only [mul_le_mul_of_nonneg_right he hb])

theorem pin_mark_change (h : ‖U e‖ ≤ t*B) (hp : |p-q| ≤ 512) :
    ‖marked e p U-marked e q U‖ ≤ 512*(t*B) := by
  rw [marked,marked,← sub_smul,← Complex.ofReal_sub,norm_smul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul hp h (norm_nonneg _) (by norm_num)

end Critical.LinearFlow.Meter
