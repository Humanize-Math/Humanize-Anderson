import Critical.TransitArcShapeScreen
import Critical.TransitArcClockLow

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance arcShapeValueSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local notation "I" => Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M : ℝ}


open Trajectory.FirstContact.Outer.Modulation Trajectory.Body
variable {L : Coordinates.Kinetic} {k : I}

open TwoLoop.Return.Difference
variable {i j : Fin 4} {R T U : Op} {w C A B p q : ℝ} {e : E₀}

theorem shape_shift_gap (ht : 0 < t) (hx : 0 < p) (hy : 0 < q) :
    |correctionSymbol t p - correctionSymbol t q| ≤ |p-q| := by
  have hd (x) (hx : x ∈ Ioi (0:ℝ)) :
      HasDerivAt (correctionSymbol t) (Shape.first t x) x :=
    corrSlope_deriv ht hx (hasDerivAt_id' x)
  have he := (convex_Ioi (0:ℝ)).norm_image_sub_le_of_norm_deriv_le
    (f:=correctionSymbol t) (C:=1) (fun u hu => (hd u hu).differentiableAt)
    (fun u hu => by
      rw [(hd u hu).deriv,Real.norm_eq_abs]
      exact (Shape.first_le ht hu).trans (Shape.scale ht hu).1) hy hx
  simpa only [Real.norm_eq_abs,one_mul] using he

theorem shape_zero (ht : 0 < t) (hu : t ≤ 1) (hx : ‖x‖ ≤ 1/8) :
    0 < refSum t x 0 ∧ t*refSum t x 0 ≤ 2 := by
  refine ⟨refSum_pos ht hx _,?_⟩
  have he : refSymbol x 0 = 1 := by
    simp [refSymbol,Modes.matrixSymbol,Modes.matrixForm,periodicFrequency]
  rw [refSum,refShift,he]
  linarith only [hu,(Shape.scale ht zero_lt_one).1]

theorem Switched.shape_change (h : Switched i j k) (ht : 0 < t) (hx : ‖x‖ ≤ 1/8) :
    |refSum t x k - refSum t x 0| ≤ 512 := by
  have hf : frequency k ≤ 128 := by
    rcases h with rfl|rfl
    · exact direction_bound i j
    change squareSum (periodicFrequency 1 (-(direction i j))) ≤ 128
    simpa only [squareSum,periodicFrequency,gridPoint,Pi.neg_apply,Int.cast_neg,
      mul_neg,neg_sq] using direction_bound i j
  have hz := (cube (0,0,x) hx).bound (by norm_num) k
  change |refSymbol x k - massiveFrequency 1 k| ≤ _ at hz
  have hh : refSymbol x k ≤ 255 := by
    linarith only [(abs_le.mp hz).2,hf,show massiveFrequency 1 k = 1+frequency k from rfl]
  have he : refSymbol x 0 = 1 := by
    simp [refSymbol,Modes.matrixSymbol,Modes.matrixForm,periodicFrequency]
  have hv : |refSymbol x k - refSymbol x 0| ≤ 256 := by
    rw [he,abs_le]
    constructor <;> linarith only [hh,refSymbol_pos hx k]
  rw [refSum,refSum,add_sub_add_comm]
  exact (abs_add_le _ _).trans ((add_le_add hv
    ((shape_shift_gap ht (refSymbol_pos hx k) (refSymbol_pos hx 0)).trans hv)).trans (by norm_num))

end Critical.LinearFlow.Meter
