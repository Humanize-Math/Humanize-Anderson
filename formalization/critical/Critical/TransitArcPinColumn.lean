import Critical.TransitArcPinPrice
import Critical.TransitArcPinCross

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance arcPinColumnSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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


def pinPrice (C : ℝ) :=
  (512*C*256+(256*C+1)*512)*14000000 + 16*(2*C+1)*14000000

theorem pin_column (h : SmoothAt (modShift (direction i j)) R (Real.sqrt t) (C*t))
    (hR : Symmetric R) (ht : 0 < t) (hu : t ≤ 1) (hx : ‖x‖ ≤ 1/8) (hc : 0 ≤ C)
    (hT : SmoothAt (modShift (direction i j)) T (Real.sqrt t) (14000000*‖a‖/t))
    (hU : Pinned (modShift (direction i j)) U (mode (-direction i j)) (Real.sqrt t) (t*B))
    (hk : ∀ k, Switched i j k → ‖U (mode k)‖ ≤ t*B) :
    let V := fun k => displacement (mode k) (refSum t x k) R
    let W := fun k => marked (mode k) (refSum t x k) U
    |cosine (fun k => quadratic T (V k) (W k)) i j| ≤ ‖a‖*pinPrice C*B := by
  intro V W
  let p := refSum t x 0
  let F := shapeOp p R
  let Y := F*T*U
  obtain ⟨hp,hp'⟩ := shape_zero ht hu hx
  have hw := Real.sqrt_nonneg t
  have hb := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hU.zero) ht
  have hf := shape_displacement_smooth h hw hc hp hp'
  have hg := (hU.left (hf.mul hT hw) hw).cosine_bound
  rw [Real.sq_sqrt ht.le] at hg
  have he (k : I) := (torusOperatorMode_orthonormal 1).norm_eq_one k
  refine le_trans (shape_two_sides (v:=fun k => p*entry (mode k) Y) (A:=
    (512*(C*t)*(256*B)+(256*C+1)*(512*(t*B)))*(14000000*‖a‖/t))
    (B:=16*(2*C+1)*14000000*‖a‖*B) ?_ ?_ ?_) ?_
  · exact pin_cross hR T U (mode 0) p
  · intro k hk'
    dsimp only [Y,F,V,W]
    rw [← pin_cross hR]
    exact (pin_diff T
      (shape_displacement h.zero hp (hp'.trans (by norm_num)) hc (he k))
      (pin_mark (hk k hk') ht (refSum_pos ht hx _) (hk'.price ht hu hx))
      (shape_displacement_change h.zero (hk'.shape_change ht hx) (he k))
      (pin_mark_change (hk k hk') (hk'.shape_change ht hx))).trans
      (mul_le_mul_of_nonneg_left hT.zero (by positivity))
  · rw [pin_scale,abs_mul,abs_of_pos hp]
    refine (mul_le_mul_of_nonneg_left hg hp.le).trans ?_
    have hp₁ : refSum t x 0 ≤ 2/t := (le_div_iff₀ ht).mpr (by rwa [mul_comm])
    refine (mul_le_mul_of_nonneg_right hp₁ (by positivity)).trans_eq ?_
    field_simp
    ring
  · unfold pinPrice
    apply le_of_eq
    field_simp
    ring

end Critical.LinearFlow.Meter
