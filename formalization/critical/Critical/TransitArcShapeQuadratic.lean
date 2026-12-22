import Critical.TransitArcShapeValue

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance arcShapeQuadraticSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local notation "I" => Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M : ℝ}


open Trajectory.FirstContact.Outer.Modulation Trajectory.Body
variable {L : Coordinates.Kinetic} {k : I}

open TwoLoop.Return.Difference
variable {i j : Fin 4} {R T U : Op} {w C A B p q : ℝ} {e : E₀}

variable {f g : E₀}

theorem shape_quadratic (T : Op) (f g : E₀) :
    |quadratic T f g| ≤ ‖f‖*(‖T‖*‖g‖) :=
  (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (T.le_opNorm _) (norm_nonneg _)))

theorem shape_square_diff (T : Op) (h₁ : ‖f‖ ≤ A) (h₂ : ‖g‖ ≤ A)
    (h₃ : ‖f-g‖ ≤ B) :
    |quadratic T f f - quadratic T g g| ≤ 2*A*B*‖T‖ := by
  have ha := (norm_nonneg _).trans h₁
  have hb := (norm_nonneg _).trans h₃
  have he : quadratic T f f - quadratic T g g =
      quadratic T (f-g) f + quadratic T g (f-g) := by
    simp only [quadratic,map_sub,inner_sub_left,inner_sub_right,Complex.sub_re]
    ring
  rw [he]
  refine (abs_add_le _ _).trans ((add_le_add (shape_quadratic _ _ _)
    (shape_quadratic _ _ _)).trans ?_)
  refine le_trans (b:=B*(‖T‖*A)+A*(‖T‖*B)) ?_ (le_of_eq (by ring))
  gcongr

theorem shape_displacement (hr : ‖R‖ ≤ C*t) (hp : 0 < p) (hu : t*p ≤ 256)
    (hc : 0 ≤ C) (he : ‖e‖ = 1) :
    ‖displacement e p R‖ ≤ 256*C+1 := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg hp.le,he]
  have hh := R.le_of_opNorm_le hr e
  rw [he,mul_one] at hh
  exact add_le_add (le_trans (mul_le_mul_of_nonneg_left hh hp.le)
    (by linarith only [mul_le_mul_of_nonneg_right hu hc])) le_rfl

theorem shape_displacement_change (hr : ‖R‖ ≤ C*t) (hp : |p-q| ≤ 512)
    (he : ‖e‖ = 1) :
    ‖displacement e p R-displacement e q R‖ ≤ 512*(C*t) := by
  rw [displacement,displacement,sub_sub_sub_cancel_right,← sub_smul,
    ← Complex.ofReal_sub,norm_smul,Complex.norm_real,Real.norm_eq_abs]
  have hh := R.le_of_opNorm_le hr e
  rw [he,mul_one] at hh
  exact mul_le_mul hp hh (norm_nonneg _) (by norm_num)

end Critical.LinearFlow.Meter
