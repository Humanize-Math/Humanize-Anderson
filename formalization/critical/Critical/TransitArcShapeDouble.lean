import Critical.TransitArcShapeValue

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance arcShapeDoubleSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local notation "I" => Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M : ℝ}


open Trajectory.FirstContact.Outer.Modulation Trajectory.Body
variable {L : Coordinates.Kinetic} {k : I}

open TwoLoop.Return.Difference
variable {i j : Fin 4} {R T U : Op} {w C A B p q : ℝ} {e : E₀}

local notation "modShift" => Trajectory.FirstContact.Outer.Modulation.shift
local notation "mode" => torusOperatorMode 1

theorem shape_cosine (h : SmoothAt (modShift (direction i j)) R w A) :
    |cosine (fun k => entry (mode k) R) i j| ≤ w^2*A/2 := by
  let k := direction i j
  have he := shift_price k R
  rw [second_pair (shift_dual k)] at he
  simp only [double,bracket_one,show ∀ T : Op, bracket T 0 = 0 by simp [bracket],
    ContinuousLinearMap.zero_apply,inner_zero_left,ContinuousLinearMap.one_apply,
    mul_zero,sub_zero,zero_add] at he
  have hm := torusOperatorMode_orthonormal 1
  have hh : ‖⟪mode k, double (modShift k) R (mode (-k))⟫_ℂ‖ ≤ w^2*A := by
    refine (norm_inner_le_norm _ _).trans ?_
    rw [hm.norm_eq_one,one_mul]
    exact ((double (modShift k) R).le_of_opNorm_le h.two _).trans_eq (by rw [hm.norm_eq_one,mul_one])
  unfold double at hh
  rw [he] at hh
  have ht := (Complex.abs_re_le_norm _).trans hh
  rw [Complex.add_re,Complex.sub_re,two_mul,Complex.add_re] at ht
  rw [cosine,abs_div,abs_of_pos (zero_lt_one.trans_le unit_range.1)]
  refine (div_le_self (abs_nonneg _) unit_range.1).trans ?_
  unfold entry
  change |(⟪mode 0,R (mode 0)⟫_ℂ).re -
    ((⟪mode k,R (mode k)⟫_ℂ).re+(⟪mode (-k),R (mode (-k))⟫_ℂ).re)/2| ≤ _
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp ht]

end Critical.LinearFlow.Meter
