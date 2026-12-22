import Critical.TransitArcShapeDisplacement
import Critical.TransitArcShapeDouble
import Critical.TransitArcShapeQuadratic

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance arcShapeEnergySeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local notation "I" => Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M : ℝ}


open Trajectory.FirstContact.Outer.Modulation Trajectory.Body
variable {L : Coordinates.Kinetic} {k : I}

open TwoLoop.Return.Difference
variable {i j : Fin 4} {R T U : Op} {w C A B p q : ℝ} {e : E₀}

local notation "modShift" => Trajectory.FirstContact.Outer.Modulation.shift
local notation "mode" => torusOperatorMode 1

theorem shape_two_sides {u v : I → ℝ} (he : u 0 = v 0)
    (hu : ∀ k, Switched i j k → |u k-v k| ≤ A)
    (hv : |cosine v i j| ≤ B) :
    |cosine u i j| ≤ A+B := by
  refine le_trans (le_of_eq (congrArg (fun y : ℝ => |y|)
    (sub_add_cancel (cosine u i j) (cosine v i j)).symm)) ((abs_add_le _ _).trans (add_le_add ?_ hv))
  rw [cosine,cosine,← sub_div,abs_div,abs_of_pos (zero_lt_one.trans_le unit_range.1)]
  refine (div_le_self (abs_nonneg _) unit_range.1).trans ?_
  rw [he,abs_le]
  constructor <;> linarith only [abs_le.mp (hu _ (Or.inl rfl)),abs_le.mp (hu _ (Or.inr rfl))]

def shapePrice (C : ℝ) :=
  2*(256*C+1)*(512*C)*14000000 + 8*(2*C+1)^2*14000000

theorem shape_energy (h : SmoothAt (modShift (direction i j)) R (Real.sqrt t) (C*t))
    (hR : Symmetric R) (ht : 0 < t) (hu : t ≤ 1) (hx : ‖x‖ ≤ 1/8) (hc : 0 ≤ C)
    (hT : SmoothAt (modShift (direction i j)) T (Real.sqrt t) (14000000*‖a‖/t)) :
    let V := fun k => displacement (mode k) (refSum t x k) R
    |cosine (fun k => quadratic T (V k) (V k)) i j| ≤ ‖a‖*shapePrice C := by
  intro V
  let p := refSum t x 0
  let F := shapeOp p R
  let U := F*T*F
  obtain ⟨hp,hp'⟩ := shape_zero ht hu hx
  have hw := Real.sqrt_nonneg t
  have hf := shape_displacement_smooth h hw hc hp hp'
  have hg := shape_cosine ((hf.mul hT hw).mul hf hw)
  rw [Real.sq_sqrt ht.le] at hg
  have he (k : I) := (torusOperatorMode_orthonormal 1).norm_eq_one k
  refine le_trans (shape_two_sides (v:=fun k => entry (mode k) U) (A:=
    2*(256*C+1)*(512*(C*t))*(14000000*‖a‖/t)) ?_ ?_ hg) ?_
  · exact shape_quadratic_entry hR p (mode 0) T
  · intro k hk
    dsimp only [U,F,V]
    rw [← shape_quadratic_entry hR]
    exact (shape_square_diff T
      (shape_displacement h.zero (refSum_pos ht hx _) (hk.price ht hu hx) hc (he k))
      (shape_displacement h.zero hp (hp'.trans (by norm_num)) hc (he k))
      (shape_displacement_change h.zero (hk.shape_change ht hx) (he k))).trans
      (mul_le_mul_of_nonneg_left hT.zero (by positivity))
  · unfold shapePrice
    apply le_of_eq
    field_simp
    ring

end Critical.LinearFlow.Meter
